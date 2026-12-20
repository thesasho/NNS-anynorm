# Build and Query on the word RAM

The [complete listing](NormANN/Source/BuildQuery.lean) puts [shared routines](NormANN/Source/BuildQuery.lean#L33), [Build](NormANN/Source/BuildQuery.lean#L487), [Query](NormANN/Source/BuildQuery.lean#L678) and [the proof for the compiled pair](NormANN/Source/BuildQuery.lean#L737) in one Lean file.

The [program sources](NormANN/Source/Programs.lean) are C-like RamLang functions embedded in Lean. Run `./lean/source-report.sh --list` from the repository root after [bootstrapping](README.md#verify-the-formalization) to read all 571 lines, with the shared routines first. [`Shape.machines`](NormANN/Finish.lean#L7-L12) and [`Shape.standard_width`](NormANN/BitSpace.lean#L12-L23) specify the two compiled arrays by name. [`NormANN.verified`](NormANN/Finish.lean#L15) uses the same [witnesses](NormANN/Source/Correctness.lean#L33-L34).

| Entry function | Compiled definition | Listing | Static calls | Stack reservation |
|---|---|---|---:|---:|
| [`build`](NormANN/Source/Algorithm/Build.lean#L25) | [`Source.buildProgram`](NormANN/Source/Proof/BuildImage.lean#L10-L12) | [6,340 instructions](Build.asm) | 112 | 345 words |
| [`query`](NormANN/Source/Algorithm/Query.lean#L20) | [`Source.queryProgram`](NormANN/Source/Proof/QueryImage.lean#L10-L12) | [5,015 instructions](Query.asm) | 94 | 244 words |

## Entry and memory layout

[Both adapters](NormANN/Source/Proof/Public.lean) start at PC 0 with $n,d,k,B,w$ in `r0..r4`. Build receives `r5 = 0` and the [encoded data](theorem-statement.md#encoding-and-entry-state) at address zero. It returns the length $K$ of the retained prefix in `r0`. Query receives $K$ in `r5` and the query point at address $K$. Only the first $K$ words need to survive between calls. Each point occupies $4d$ words, starting at $4di$ for zero-based ID $i$.

[`retained_size`](NormANN/Source/Algorithm/Sizing.lean) fills a context at the address `ctx`. Build first calls it with a [temporary context and a 65-word stack](NormANN/Source/Proof/Bootstrap.lean) after the data. It can then place the permanent context beyond the forest and ID buffers. Query already has $K$ for locating its context and calls the same sizing function on the permanent stack.

| Offsets from `ctx` | Contents in order |
|---|---|
| 0–5 | $n,d,k,B,w,K$ |
| 6–9 | Number of scales, precision parameter $u$, tree height bound, number of trees |
| 10–13 | Attempts per node, words per sample, words per tree, radius $R$ |
| 14–33 | Five-word scale or distance, five-word comparison value and two wide temporaries |

The [memory partition](NormANN/Source/Proof/Layout.lean) places four $d$-word vectors immediately before `ctx`, starting at $K+18n$ for Build and $K+4d$ for Query. The last vector is the norm buffer. The stack starts at `ctx + 256`. [Sizing](NormANN/Source/Proof/Sizing.lean) proves the parameter formulas. [Arena](NormANN/Source/Proof/Arena.lean) and [Layout](NormANN/Source/Proof/Layout.lean) bound the addresses.

## Building the forest

```c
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
```

[`build_tree`](NormANN/Source/Algorithm/Build.lean#L15) fills an ID buffer at address $K$, queues the root and calls `grow`. The other buffer starts at $K+n$. Tree $i$ starts at $4dn+i\cdot\text{treeWords}$. The tree region holds $4n$ records with stride $3+\text{sampleWords}$. The [initialization](NormANN/Source/Proof/InitIds.lean), [one-tree contract](NormANN/Source/Proof/BuildTree.lean) and [outer loop](NormANN/Source/Proof/BuildForest.lean) establish the retained forest on every random image.

1. [`grow` and `process`](NormANN/Source/Algorithm/Tree.lean) follow a linked list of jobs, each stored in the first five words of its future record. A job contains the source and destination ID pointers, length, random cursor and next job. Empty lists and singletons finish immediately. [Jobs](NormANN/Source/Proof/Jobs.lean) and [Terminals](NormANN/Source/Proof/Terminals.lean) verify these accesses.
2. [`sample_node`](NormANN/Source/Algorithm/Sample.lean) caps the number of trials. A selector outside the current list causes a retry. Otherwise `draw` copies the trial's random sample to `node + 3` and tries an anchor. [Draw](NormANN/Source/Proof/Draw.lean) and [SampleNode](NormANN/Source/Proof/SampleNode.lean) verify offsets, rejected trials and exhaustion. Nodes at one depth use the same random block.
3. [`choose`](NormANN/Source/Algorithm/Filter.lean) keeps a center if at most half the IDs fail its distance test. Otherwise it makes two stable passes by cut color. Each side must have size at most $4095/4096$ of the input. See [Collect](NormANN/Source/Proof/Collect.lean) and [Choose](NormANN/Source/Proof/Choose.lean).
4. [`fork`](NormANN/Source/Algorithm/Tree.lean) saves the header and queues both children with the ID buffers exchanged. The left child follows the parent. The right child follows the left reservation of $\max(1,4s-1)$ records for $s$ left IDs. The [fork](NormANN/Source/Proof/Fork.lean), [sibling](NormANN/Source/Proof/Siblings.lean) and [traversal](NormANN/Source/Proof/Grow.lean) proofs account for pending work. Tree depth never adds recursive call frames.

## Looking up a query

```c
fn query(ctx) {
  let point = retained_size(ctx);
  return lookup(ctx, point, 4 * load(ctx + 1) * load(ctx));
}
```

[`lookup`](NormANN/Source/Algorithm/Query.lean) visits roots in order until [`search`](NormANN/Source/Algorithm/Path.lean) returns a nonzero answer. It uses the same stride and [record interpretation](NormANN/Source/Proof/Records.lean) as Build. A failed tree returns zero to `lookup`. If every tree fails, Query returns zero.

| Tag at `node` | Live payload | Action |
|---|---|---|
| 0 | None | Fail this tree. |
| 1 | ID at +1 | Return ID + 1 if the distance test passes, otherwise fail this tree. |
| 2 | Center ID at +1 | Return ID + 1 on success, otherwise visit the adjacent child. |
| 3 | Anchor ID at +1, absolute right address at +2, sample at +3 | Run `paint` on the query and anchor. Color 1 goes right, color 0 to the adjacent child. |

[Path](NormANN/Source/Proof/Path.lean), [Lookup](NormANN/Source/Proof/Lookup.lean) and [QueryEntry](NormANN/Source/Proof/QueryEntry.lean) prove termination, return values, preservation of the prefix and cost. Query reads its seeds from the retained records and never reads random memory.

## Shared numerical routines

| Implementation | Purpose | Contracts |
|---|---|---|
| [Wide](NormANN/Source/Algorithm/Wide.lean) and [Arithmetic](NormANN/Source/Algorithm/Arithmetic.lean) | Decode inputs, compare five signed coefficients, form linear combinations and divide by bisection. | [Carry](NormANN/Source/Proof/Carry.lean), [Decode](NormANN/Source/Proof/Decode.lean), [Compare](NormANN/Source/Proof/Compare.lean), [Division](NormANN/Source/Proof/Division.lean) |
| [Distance](NormANN/Source/Algorithm/Distance.lean) | Scan for a scale, fill the signed grid and call `norm`. Build checks with multiplier 3 and Query with 5. `normalize` supplies the solver denominator. | [Scan](NormANN/Source/Proof/Scan.lean), [Fill](NormANN/Source/Proof/Fill.lean), [Measure](NormANN/Source/Proof/Measure.lean), [Distance](NormANN/Source/Proof/Distance.lean) |
| [Objective](NormANN/Source/Algorithm/Objective.lean) | Evaluate a perturbed objective and try a two-sided finite-difference stencil on one stored draw. | [Evaluate](NormANN/Source/Proof/Evaluate.lean), [Stencil](NormANN/Source/Proof/Stencil.lean), [Attempt](NormANN/Source/Proof/Attempt.lean) |
| [Solver](NormANN/Source/Algorithm/Solver.lean) | Retry, project the updates, accumulate iterates and combine threshold signs. `paint` uses the fallback signs if any scale fails. | [Retry](NormANN/Source/Proof/Retry.lean), [Advance](NormANN/Source/Proof/Advance.lean), [Solve](NormANN/Source/Proof/Solve.lean), [Paint](NormANN/Source/Proof/Paint.lean) |

## Stack calls and the norm port

[RamLang's calling convention](vendor/RamLang/CallingConvention.lean) assigns `r0` to the next free stack word, `r1` to the frame base, `r2` to the exclusive limit, `r3` to the return PC and `r4` to the result. Every call checks available space, saves the caller's frame pointer at offset 0 and writes arguments from offset 2. The callee stores its link at offset 1. It restores the pointers and returns via `jmpr r3`. [Stack analysis](NormANN/Source/Compiler/Stack.lean) accounts for the caller and the largest reachable callee. [Linking](NormANN/Source/Compiler/PortLink.lean) emits one body per function in each image. Calls in expressions, leaf calls and calls in return position all use frames.

There is one [external declaration](NormANN/Source/Algorithm/Oracle.lean).

```c
fn norm(buffer);
```

[`measure`](NormANN/Source/Algorithm/Distance.lean#L38) and [`evaluate_at`](NormANN/Source/Algorithm/Objective.lean#L44) pass the address of $d$ signed words. In [Build](Build.asm#L72-L85) and [Query](Query.asm#L72-L85) the three-word frame begins execution at PC 71. The [stub](NormANN/Source/Compiler/PortStub.lean) saves the stack pointer in `r10` and loads the argument into `r0`. PC 76 is the unique marked instruction.

```asm
mov r10, r0
add r8, r1, 2
load r0, [r8]
norm
mov r4, r0
mov r0, r10
```

The [machine port](NormANN/Spec.lean#L58-L64) replaces `r0` with a signed reply. The [accuracy assumption](theorem-statement.md#oracle-contract) is external. One request costs one step, and all surrounding instructions are charged separately. [PortSimulation](NormANN/Source/Compiler/PortSimulation.lean) and [PortTransfer](NormANN/Source/Compiler/PortTransfer.lean) connect source contracts to machine executions.

## Verification and reproduction

The [Build](NormANN/Source/Proof/BuildMachine.lean) and [Query](NormANN/Source/Proof/QueryMachine.lean) machine theorems include stack traffic, startup and halt. [Compose](NormANN/Source/Proof/Compose.lean) transfers soundness and fixed-query success through the retained prefix. [Correctness](NormANN/Source/Correctness.lean) gives the [public bounds](theorem-statement.md#concrete-choices).

Run `./lean/check.sh` for the build, fixtures, [axiom audit](Audit.lean), [call-site inspection](NormANN/Source/Proof/Inspection.lean), [source report](source-lines.md) and byte comparison. Run `./lean/extract.sh` to rewrite the two annotated listings, or `./lean/extract.sh --check` to compare fresh exports without modifying them. See the [assembly reference](README.md#read-the-word-ram-assembly) for instruction semantics.
