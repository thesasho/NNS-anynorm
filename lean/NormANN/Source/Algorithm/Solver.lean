import NormANN.Source.Algorithm.Objective

namespace NormANN.Source.Algorithm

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

end NormANN.Source.Algorithm
