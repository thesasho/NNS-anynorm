import NormANN.Source.Correctness

/-!
# Build and Query for approximate near-neighbor search

This file contains both complete RamLang programs. The last section links them
and proves the guarantee for the compiled pair. The shared functions occur once.
The two entry points are `fn build(ctx)` and `fn query(ctx)`.

All variables are w-bit words. Arithmetic wraps, comparisons are unsigned and
right shifts are logical. Addresses count words. The primitives `load` and
`store` access ordinary memory. Only Build uses `random`, an indexed read of
the fixed random image. Every function call uses a stack frame.

The entry adapter receives n, d, k, B, w and the retained length in r0 through
r5. Build starts with length zero and the input at address zero. The adapter
calls retained_size on a temporary stack before relocating the context.
Build returns K, the number of words to keep. Query receives K and reads the
query at K. It returns a one-based data ID, or zero on failure.

Context offsets
* 0 through 5 hold n, d, k, B, w and K.
* 6 through 9 hold levels, precision parameter u, height and tree count.
* 10 through 13 hold the trial cap, sample words, tree words and radius.
* 14 through 33 hold four five-word arithmetic temporaries.

The four d-word vectors immediately before ctx hold iterates, accumulated
iterates, slopes and the norm argument. Stack frames start at ctx + 256.
-/

namespace NormANN.Source.Listing

/-! ## Shared arithmetic and the norm port -/

def wide : Bundle := ram_module Wide {
  fn carry(x, y, width) {
    let k = width >> 1;
    let bias = ((0 - 1) >> 1) + 1;
    return ((x + bias) >> k) - (bias >> k) + y;
  }
}

-- The caller supplies an accurate norm for the chosen space. The linker
-- implements this signature by the stack routine immediately below.
def oracle : Bundle := ram_extern Oracle after wide {
  fn norm(buffer);
}

/-- The exact routine in both images. The marked halt at PC 76 performs
    one norm request on d signed words and returns the signed reply in r0. -/
theorem norm_code : RamLang.Compiler.prologue ++ Port.stub = [
    .add 8 (.reg 1) (.imm 1), .store (.reg 8) (.reg 3),  -- save link
    .mov 10 (.reg 0),                                    -- save stack pointer
    .add 8 (.reg 1) (.imm 2), .load 0 (.reg 8),          -- load buffer address
    .halt,                                               -- norm port
    .mov 4 (.reg 0), .mov 0 (.reg 10),                   -- result and stack
    .add 8 (.reg 1) (.imm 1), .load 3 (.reg 8),          -- restore link
    .load 9 (.reg 1), .mov 0 (.reg 1), .mov 1 (.reg 9),  -- release frame
    .jumpReg (.reg 3)] := rfl

/-! ## Sizing, wide arithmetic and distance tests -/

/-- Context slots 0 through 4 hold n, d, k, B and the word width.
    Slot 5 becomes the retained length. Slots 6 through 13 hold the
    derived parameters in the order used by the numerical routines. -/
def sizing : Bundle := ram_module Sizing after oracle {
  fn count_digits(x, shift) {
    let count = 0;
    while (x != 0) {
      x = x >> shift;
      count = count + 1;
    }
    return count;
  }

  fn quotient(x, k) {
    let q = 0;
    while (k <= x) {
      x = x - k;
      q = q + 1;
    }
    return q;
  }

  fn power(width, exponent) {
    return ((0 - 1) >> (width - exponent)) + 1;
  }

  fn retained_size(ctx) {
    let n = load(ctx);
    let d = load(ctx + 1);
    let k = load(ctx + 2);
    let width = load(ctx + 4);

    let levels = count_digits(4 * d - 1, 2) + 1;
    let digits = 30 + count_digits(d * k - 1, 1);
    let depth = count_digits(n - 1, 1);
    let height = 4096 * depth + 1;
    let copies = power(width, quotient(depth + k - 1, k)) * 7;
    let cap = 4096 * (14 + count_digits(k, 1));

    let iterations = power(width, 14 * digits);
    let sample = levels * (iterations * (20 * digits * d)) + levels * d;
    let tree = (3 + sample) * (4 * n);
    let kept = 4 * d * n + tree * copies;
    let radius = 70368744177664 * levels * (k * k);

    store(ctx + 5, kept);
    store(ctx + 6, levels);
    store(ctx + 7, digits);
    store(ctx + 8, height);
    store(ctx + 9, copies);
    store(ctx + 10, cap);
    store(ctx + 11, sample);
    store(ctx + 12, tree);
    store(ctx + 13, radius);
    return kept;
  }
}

/-- Each wide pointer refers to five consecutive words. Linear combinations
    include copies, negation and subtraction. An output may equal an input
    pointer or be disjoint from its slice. -/
def arithmetic : Bundle := ram_module Arithmetic after sizing {
  fn wide_linear(out, x, a, y, b) {
    let i = 0;
    while (i < 5) {
      store(out + i, a * load(x + i) + b * load(y + i));
      i = i + 1;
    }
    return out;
  }

  fn wide_split(out, a, b, c, width) {
    let half = width >> 1;
    let radix = power(width, half);
    let extra = power(width, width % 2);
    store(out, a % radix);
    store(out + 1, a >> half);
    store(out + 2, extra * (b % radix));
    store(out + 3, extra * (b >> half));
    store(out + 4, extra * extra * c);
    return out;
  }

  fn wide_input(out, ptr, width) {
    let sign = load(ptr);
    wide_split(out, load(ptr + 1), load(ptr + 2), load(ptr + 3), width);
    if (sign != 0) {
      wide_linear(out, out, 0 - 1, out, 0);
    }
    return out;
  }

  fn wide_unit(out, precision, width) {
    let high = 0;
    if (precision == width) {
      high = 1;
    }
    return wide_split(out, power(width, precision), high, 0, width);
  }

  -- Test x >= factor * y, propagating the signed carry once per digit.
  fn wide_ge(x, y, factor, width) {
    let t = load(x) - factor * load(y);
    let i = 1;
    while (i < 5) {
      t = carry(t, load(x + i) - factor * load(y + i), width);
      i = i + 1;
    }
    if (t < power(width, width - 1)) {
      return 1;
    }
    return 0;
  }

  fn wide_abs(out, x, width) {
    let a = 1;
    if (wide_ge(x, x, 0, width) == 0) {
      a = 0 - 1;
    }
    return wide_linear(out, x, a, x, 0);
  }

  fn wide_max(out, x, y, width) {
    if (wide_ge(x, y, 1, width) == 1) {
      return wide_linear(out, x, 1, x, 0);
    }
    return wide_linear(out, y, 1, y, 0);
  }

  fn wide_div(x, den, bits, width) {
    let z = power(width, bits);
    let lo = 0 - z;
    let step = z + z;
    let rounds = bits + 2;
    while (rounds != 0) {
      let mid = lo + step;
      if (wide_ge(x, den, mid, width) == 1) {
        lo = mid;
      }
      step = step >> 1;
      rounds = rounds - 1;
    }
    return lo;
  }
}

/-- Slots 14–18 hold the running scale and then the distance. Slots 19–23
    hold the anchor. All coordinate temporaries fit in slots 24–33. -/
def distance : Bundle := ram_module Distance after arithmetic {
  fn difference(tmp, x, y, i, width) {
    let offset = 4 * i;
    let other = tmp + 5;
    wide_input(tmp, x + offset, width);
    wide_input(other, y + offset, width);
    return wide_linear(tmp, tmp, 1, other, 0 - 1);
  }

  fn scan(den, tmp, x, y, d, width) {
    let i = 0;
    while (i < d) {
      difference(tmp, x, y, i, width);
      wide_abs(tmp, tmp, width);
      wide_max(den, den, tmp, width);
      i = i + 1;
    }
    return den;
  }

  fn fill_grid(buf, den, tmp, x, y, d, width, bits, factor) {
    let i = 0;
    while (i < d) {
      difference(tmp, x, y, i, width);
      wide_linear(tmp, tmp, factor, tmp, 0);
      store(buf + i, wide_div(tmp, den, bits, width));
      i = i + 1;
    }
    return buf;
  }

  fn measure(ctx, x, y) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let bits = 32 * load(ctx + 7);
    let factor = power(width, bits);
    let den = ctx + 14;
    let base = ctx + 19;
    let tmp = ctx + 24;
    wide_unit(den, load(ctx + 3), width);
    wide_linear(den, den, load(ctx + 13), den, 0);
    wide_linear(base, den, factor, den, 0);
    scan(den, tmp, x, y, d, width);
    let buf = fill_grid(ctx - d, den, tmp, x, y, d, width, bits, factor);
    let value = norm(buf) + d + 1;
    return wide_linear(den, den, value, den, 0);
  }

  fn check(ctx, x, y, multiplier) {
    let dist = measure(ctx, x, y);
    let base = ctx + 19;
    wide_linear(base, base, multiplier, base, 0);
    return wide_ge(base, dist, 1, load(ctx + 4));
  }

  fn normalize(ctx, x, y) {
    let dist = measure(ctx, x, y);
    return wide_max(dist, ctx + 19, dist, load(ctx + 4));
  }
}

/-! ## Shared cut evaluation

A stored sample contains all the perturbations followed by the thresholds.
Both construction and lookup run paint on the same sample. A failed solver
uses the zero-vector signs at every level.
-/

def objective : Bundle := ram_module Objective after distance {
  fn nonnegative(width, value) {
    if (value < power(width, width - 1)) {
      return 1;
    }
    return 0;
  }

  fn signed_shift(width, value, count) {
    if (nonnegative(width, value) == 1) {
      return value >> count;
    }
    return 0 - ((0 - value - 1) >> count) - 1;
  }

  fn sample_at(iter, draw, i, width, u, axis, delta) {
    let j = load(draw + i) % power(width, 10 * u);
    let v = load(iter + i) * power(width, 4 * u) + 16 * (j + 1);
    if (i == axis) {
      v = v + delta;
    }
    return v;
  }

  fn objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale) {
    difference(tmp, x, y, i, width);
    wide_linear(tmp, tmp, power(width, 32 * u), tmp, 0);
    let weight = v * power(width, level);
    wide_linear(tmp, tmp, scale, den, 0 - weight);
    wide_linear(tmp, tmp, power(width, 31 * u), tmp, 0);
    return wide_div(tmp, divisor, 32 * u, width);
  }

  fn objective_reply(width, u, value, squares) {
    let r = 512 * power(width, 7 * u) * value + squares + 16 * power(width, 12 * u);
    return signed_shift(width, r, 12 * u + 5);
  }

  -- Reuse the same denominator and the current iterate throughout the stencil.
  fn evaluate_at(ctx, x, y, level, draw, axis, delta) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let u = load(ctx + 7);
    let den = ctx + 14;
    let divisor = ctx + 19;
    let tmp = ctx + 24;
    let iter = ctx - 4 * d;
    let buf = ctx - d;
    let scale = 16 * power(width, 19 * u);
    wide_linear(divisor, den, scale, den, 0);
    let sum = 0;
    let i = 0;
    while (i < d) {
      let v = sample_at(iter, draw, i, width, u, axis, delta);
      sum = sum + v * v;
      store(buf + i, objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale));
      i = i + 1;
    }
    return objective_reply(width, u, norm(buf), sum);
  }

  fn attempt(ctx, x, y, level, draw) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let slopes = ctx - 2 * d;
    let center = evaluate_at(ctx, x, y, level, draw, d, 0);
    let ok = 1;
    let i = 0;
    while (i < d) {
      let right = evaluate_at(ctx, x, y, level, draw, i, 16);
      let left = evaluate_at(ctx, x, y, level, draw, i, 0 - 16);
      let slope = right - center;
      store(slopes + i, slope);
      ok = ok * nonnegative(width, 12 - (slope - (center - left)));
      i = i + 1;
    }
    return ok;
  }
}

def solver : Bundle := ram_module Solver after objective {
  fn retry(ctx, x, y, level, draw) {
    let d = load(ctx + 1);
    let remaining = 20 * load(ctx + 7);
    while (remaining != 0) {
      if (attempt(ctx, x, y, level, draw) == 1) {
        return 1;
      }
      draw = draw + d;
      remaining = remaining - 1;
    }
    return 0;
  }

  fn clamp(width, bound, value) {
    if (nonnegative(width, value - bound) == 1) {
      return bound;
    }
    if (nonnegative(width, value + bound) == 1) {
      return value;
    }
    return 0 - bound;
  }

  fn clear(ctx) {
    let d = load(ctx + 1);
    let iter = ctx - 4 * d;
    let acc = ctx - 3 * d;
    let i = 0;
    while (i < d) {
      store(acc + i, 0);
      store(iter + i, 0);
      i = i + 1;
    }
    return 0;
  }

  fn advance(ctx) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let bound = 32 * power(width, 15 * load(ctx + 7));
    let iter = ctx - 4 * d;
    let acc = ctx - 3 * d;
    let slopes = ctx - 2 * d;
    let i = 0;
    while (i < d) {
      let value = load(iter + i);
      store(acc + i, load(acc + i) + value);
      store(iter + i, clamp(width, bound, value - load(slopes + i)));
      i = i + 1;
    }
    return 0;
  }

  fn solve(ctx, x, y, level, tape, rounds, stride) {
    clear(ctx);
    while (rounds != 0) {
      if (retry(ctx, x, y, level, tape) == 0) {
        return 0;
      }
      advance(ctx);
      tape = tape + stride;
      rounds = rounds - 1;
    }
    return 1;
  }

  fn mark(width, bins, square, value, threshold) {
    let magnitude = value;
    if (nonnegative(width, value) == 0) {
      magnitude = 0 - value;
    }
    let offset = 8 * square;
    let lhs = bins * (value * magnitude + offset) + offset;
    let rhs = (threshold + 1) * (16 * square);
    if (nonnegative(width, lhs - rhs) == 1) {
      return 0 - 1;
    }
    return 1;
  }

  fn marks(ctx, thresholds, use_acc) {
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let u = load(ctx + 7);
    let acc = ctx - 3 * d;
    let bins = power(width, 4 * u);
    let q = 16 * power(width, 29 * u);
    let parity = 1;
    let i = 0;
    while (i < d) {
      let value = use_acc * load(acc + i);
      let cut = load(thresholds + i) % bins;
      parity = parity * mark(width, bins, q * q, value, cut);
      i = i + 1;
    }
    return parity;
  }

  fn paint(ctx, x, y, seed) {
    normalize(ctx, x, y);
    let d = load(ctx + 1);
    let width = load(ctx + 4);
    let levels = load(ctx + 6);
    let u = load(ctx + 7);
    let rounds = power(width, 14 * u);
    let stride = 20 * u * d;
    let span = rounds * stride;
    let thresholds = seed + levels * span;
    let parity = 1;
    let fallback = 1;
    let ok = 1;
    let level = 0;
    while (level < levels) {
      let solved = solve(ctx, x, y, level, seed + span * level, rounds, stride);
      let cuts = thresholds + d * level;
      parity = parity * marks(ctx, cuts, solved);
      fallback = fallback * marks(ctx, cuts, 0);
      ok = ok * solved;
      level = level + 1;
    }
    if (ok == 0) {
      parity = fallback;
    }
    return nonnegative(width, parity);
  }
}

/-! ## Build

The two ID buffers alternate between source and destination at each level.
A pending node stores (src, dst, len, cursor, next) in its future record.
A completed node has tag 0 for failure, 1 for a singleton, 2 for a center
or 3 for a cut. A cut holds its anchor ID, right child address and sample.
The left child follows the parent at the next record boundary.
-/

def filtering : Bundle := ram_module Filter after solver {
  fn classify(ctx, id, anchor, node, cut) {
    let size = 4 * load(ctx + 1);
    let point = size * id;
    let center = size * anchor;
    if (cut == 1) {
      return paint(ctx, point, center, node + 3);
    }
    return check(ctx, point, center, 3);
  }

  fn collect_ids(ctx, src, len, dst, anchor, node, cut, side) {
    let count = 0;
    while (len != 0) {
      let id = load(src);
      if (classify(ctx, id, anchor, node, cut) == side) {
        store(dst + count, id);
        count = count + 1;
      }
      src = src + 1;
      len = len - 1;
    }
    return count;
  }

  fn balanced(len, left, right) {
    let limit = 4095 * len;
    if (4096 * left <= limit) {
      if (4096 * right <= limit) {
        return 3;
      }
    }
    return 0;
  }

  fn choose(ctx, src, len, dst, anchor, node) {
    let left = collect_ids(ctx, src, len, dst, anchor, node, 0, 0);
    if (2 * left <= len) {
      store(node, left);
      store(node + 1, 0);
      return 2;
    }
    left = collect_ids(ctx, src, len, dst, anchor, node, 1, 0);
    let right = collect_ids(ctx, src, len, dst + left, anchor, node, 1, 1);
    store(node, left);
    store(node + 1, right);
    return balanced(len, left, right);
  }
}

def sampling : Bundle := ram_module Sampling after filtering {
  fn copy_seed(dst, src, len) {
    let i = 0;
    while (i < len) {
      store(dst + i, random(src + i));
      i = i + 1;
    }
    return 0;
  }

  fn draw(ctx, src, len, dst, node, cursor, range) {
    let index = random(cursor) % range;
    if (index < len) {
      let anchor = load(src + index);
      copy_seed(node + 3, cursor + 1, load(ctx + 11));
      let tag = choose(ctx, src, len, dst, anchor, node);
      store(node + 2, anchor);
      return tag;
    }
    return 0;
  }

  fn sample_node(ctx, src, len, dst, node, cursor) {
    let range = power(load(ctx + 4), count_digits(len - 1, 1));
    let n = load(ctx + 10);
    let step = 1 + load(ctx + 11);
    while (n != 0) {
      let tag = draw(ctx, src, len, dst, node, cursor, range);
      if (tag != 0) {
        return tag;
      }
      cursor = cursor + step;
      n = n - 1;
    }
    return 0;
  }
}

def tree : Bundle := ram_module Tree after sampling {
  fn enqueue(node, src, dst, len, cursor, next) {
    store(node, src);
    store(node + 1, dst);
    store(node + 2, len);
    store(node + 3, cursor);
    store(node + 4, next);
    return node;
  }

  fn quota(len) {
    if (len == 0) {
      return 1;
    }
    return 4 * len - 1;
  }

  fn fork(ctx, node, src, dst, cursor, next, tag) {
    let x = load(node);
    let y = load(node + 1);
    let anchor = load(node + 2);
    let sample = load(ctx + 11);
    let stride = 3 + sample;
    let left = node + stride;
    let right = left + stride * quota(x);
    let child = cursor + load(ctx + 10) * (1 + sample);
    store(node, tag);
    store(node + 1, anchor);
    store(node + 2, right);
    enqueue(right, dst + x, src + x, y, child, next);
    return enqueue(left, dst, src, x, child, right);
  }

  fn process(ctx, node) {
    let src = load(node);
    let dst = load(node + 1);
    let len = load(node + 2);
    let cursor = load(node + 3);
    let next = load(node + 4);
    if (len == 1) {
      store(node, 1);
      store(node + 1, load(src));
      return next;
    }
    if (1 < len) {
      let tag = sample_node(ctx, src, len, dst, node, cursor);
      if (tag != 0) {
        return fork(ctx, node, src, dst, cursor, next, tag);
      }
    }
    store(node, 0);
    return next;
  }

  fn grow(ctx, head) {
    while (head != 0) {
      head = process(ctx, head);
    }
    return 0;
  }
}

def builder : Bundle := ram_module Build after tree {
  fn init_ids(dst, n) {
    let i = 0;
    while (i < n) {
      store(dst + i, i);
      i = i + 1;
    }
    return 0;
  }

  fn build_tree(ctx, ids, i) {
    let n = load(ctx);
    let root = 4 * load(ctx + 1) * n + load(ctx + 12) * i;
    let block = load(ctx + 10) * (1 + load(ctx + 11));
    let cursor = load(ctx + 8) * block * i;
    init_ids(ids, n);
    enqueue(root, ids, ids + n, n, cursor, 0);
    return grow(ctx, root);
  }

  fn build(ctx) {
    let ids = load(ctx + 5);
    let copies = load(ctx + 9);
    let i = 0;
    while (i < copies) {
      build_tree(ctx, ids, i);
      i = i + 1;
    }
    return ids;
  }
}

/-! ## Query

Each tree contributes a single path. A failed path advances to the next root.
The first successful test returns the ID plus one, reserving zero for failure.
-/

/-- Tags 0, 1, 2 and 3 denote failure, singleton, center and cut. -/
def path : Bundle := ram_module Path after solver {
  fn search(ctx, query, node) {
    let size = 4 * load(ctx + 1);
    let stride = 3 + load(ctx + 11);
    while (1 == 1) {
      let tag = load(node);
      if (tag == 0) {
        return 0;
      }
      let id = load(node + 1);
      let point = size * id;
      if (tag == 3) {
        if (paint(ctx, query, point, node + 3) == 1) {
          node = load(node + 2);
        } else {
          node = node + stride;
        }
      } else {
        if (check(ctx, query, point, 5) == 1) {
          return id + 1;
        }
        if (tag == 1) {
          return 0;
        }
        node = node + stride;
      }
    }
    return 0;
  }
}

def query : Bundle := ram_module Query after path {
  fn lookup(ctx, point, root) {
    let count = load(ctx + 9);
    let span = load(ctx + 12);
    while (count != 0) {
      let hit = search(ctx, point, root);
      if (hit != 0) {
        return hit;
      }
      root = root + span;
      count = count - 1;
    }
    return 0;
  }

  fn query(ctx) {
    let point = retained_size(ctx);
    return lookup(ctx, point, 4 * load(ctx + 1) * load(ctx));
  }
}

/-! ## Compilation and guarantee

The equalities check both complete RamLang tables, including the entry IDs,
against the modular sources. The same check on the compiled images covers
the entry adapters, stack reservations and marked norm port.
-/

set_option maxRecDepth 60000
set_option maxHeartbeats 1200000

theorem shared_source : solver.functions = Algorithm.solver.functions := by
  simp only [solver, Algorithm.solver, objective, Algorithm.objective, distance, Algorithm.distance,
    arithmetic, Algorithm.arithmetic, sizing, Algorithm.sizing, oracle, Algorithm.oracle,
    wide, Algorithm.wide, Bundle.extend]

theorem build_source : builder.functions = Algorithm.builder.functions := by
  simp only [builder, Algorithm.builder, tree, Algorithm.tree, sampling, Algorithm.sampling,
    filtering, Algorithm.filtering, Bundle.extend, shared_source]

theorem query_source : query.functions = Algorithm.query.functions := by
  simp only [query, Algorithm.query, path, Algorithm.path, Bundle.extend, shared_source]

-- Only the proofs of validation and stack analysis are reused.
private def linkedBuild := Port.link builder "build"
  (by rw [build_source]; exact buildTable.external)
  (by unfold Bundle.program; rw [build_source]; exact buildTable.checked)
  (by unfold Bundle.program; rw [build_source]; exact buildTable.acyclic)

private def linkedQuery := Port.link query "query"
  (by rw [query_source]; exact queryTable.external)
  (by unfold Bundle.program; rw [query_source]; exact queryTable.checked)
  (by unfold Bundle.program; rw [query_source]; exact queryTable.acyclic)

def compiledBuild := Adapter.image linkedBuild true 345
def compiledQuery := Adapter.image linkedQuery false 244

private theorem linked_eq {x y : Port.Program} (ht : x.table = y.table) (hi : x.id = y.id) :
    x = y := by
  cases x
  cases y
  simp_all

theorem build_image : compiledBuild = buildProgram := by
  have eq : linkedBuild = buildTable := by
    apply linked_eq <;> simp only [linkedBuild, Port.link, buildTable, Bundle.program, build_source]
  exact congrArg (fun p => Adapter.image p true 345) eq

theorem query_image : compiledQuery = queryProgram := by
  have eq : linkedQuery = queryTable := by
    apply linked_eq <;> simp only [linkedQuery, Port.link, queryTable, Bundle.program, query_source]
  exact congrArg (fun p => Adapter.image p false 244) eq

/-- The programs compiled from this listing have the advertised resource
    bounds and implement the near-neighbor specification on every legal input. -/
theorem correct (s : Shape) (ε : ℝ) (he : 0 < ε) (he' : ε < 1) (hk : s.k = ⌈2/ε⌉₊)
    (hw : 2^55 * s.bits ≤ s.w) :
    let b := oracleBits s.d s.k
    1 ≤ b ∧ b ≤ 2^55 * Nat.clog 2 (2*s.d*s.k) ∧ s.Bounds s.budget ε (2^55) ∧
    ∀ (N : John s.d) (a : Tuple s.d → ℤ), Accurate N b a →
    ∀ P : Fin s.n → Tuple s.d, s.Legal P →
      s.Implements compiledBuild compiledQuery b s.budget N a P := by
  rw [build_image, query_image]
  exact Source.uniform s ε he he' hk hw

end NormANN.Source.Listing
