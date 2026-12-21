# Verified approximate near-neighbor search in general norms

We formalize a word-RAM version of **Theorem 1** (page 2) of
[O(log d)-Approximate Near Neighbors for General Norms (PDF)](../NNS-LogD-Paper/nns-log.pdf).
We take $r=1$ and assume dyadic input coordinates, a norm in John position,
and a unit-cost oracle for approximate norm evaluation.

Start with [`NormANN/Source/BuildQuery.lean`](NormANN/Source/BuildQuery.lean).
It contains both RamLang programs and ends with
[`NormANN.Source.Listing.correct`](NormANN/Source/BuildQuery.lean#L791-L798),
a theorem about the **compiled 16-register word-RAM programs** `compiledBuild` and `compiledQuery`.
For each fixed query with a data point within distance one, the index returns
a point within $O(\varepsilon^{-2}\log(2d))$ with probability at least 99%.

## Verify the proofs

For the **paranoid check**, run this from the repository root on Linux with
[Bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`) installed and
permitted to create a sandbox.

```sh
./lean/check.sh --paranoid
```

[`check.sh`](check.sh) uses Lean 4.35.0 and the pinned Mathlib revision. It
downloads dependencies and installs Elan if needed. Both modes build
`NormANN.Source.BuildQuery` with warnings treated as errors and audit the
transitive axioms of **every declaration** in the local and vendored Lean files.
The audit rejects files outside the import graph, `sorryAx` (including `sorry`
and `admit`), and any axiom beyond `propext`, `Quot.sound` and `Classical.choice`.
The two compiled program definitions must also be free of `Classical.choice`.

With `--paranoid`, the script also exports the following three theorems and all
their dependencies, including both compiled programs.

- [`NormANN.Source.Listing.correct`](NormANN/Source/BuildQuery.lean#L791-L798) proves the guarantee for the listing.
- [`NormANN.Source.verified`](NormANN/Source/Correctness.lean#L33-L34) proves the existence of a data structure meeting the specification.
- [`NormANN.Source.standard_width`](NormANN/Source/Correctness.lean#L42) gives the storage bound for the chosen word width.

The script runs `lake check --paranoid --from-export` on this fresh export.
All six bundled checkers must accept it, including Lean's default and paranoid
kernels, Lean4Lean, nanoda, con-leche and con-ron. Lake also checks the axioms
used in the export.

For the build and axiom audit alone, run `./lean/check.sh`. This faster check
does not require Bubblewrap.

## How to read the listing

- [Shared routines](NormANN/Source/BuildQuery.lean#L61) compute the memory layout,
  perform multiword arithmetic and test distances. [`paint`](NormANN/Source/BuildQuery.lean#L458)
  uses a stored random sample to choose a side of a cut. Both programs use the same rule.
- [`build(ctx)`](NormANN/Source/BuildQuery.lean#L666) reads the dataset at address zero
  and uses a random word image to [construct a forest](NormANN/Source/BuildQuery.lean#L487).
  Each tree stores singleton, center, cut or failure nodes. Build returns the length
  $K$ of the index in words, including the dataset.
- [`query(ctx)`](NormANN/Source/BuildQuery.lean#L731) receives $K$ and reads the query
  point at address $K$. It [follows one path per tree](NormANN/Source/BuildQuery.lean#L678)
  until a candidate passes the distance test. The result is a one-based input ID,
  or zero for failure.
- [Compilation](NormANN/Source/BuildQuery.lean#L737) checks the function tables against
  the [modular sources](NormANN/Source/Algorithm). The equalities `build_image` and
  `query_image` identify the complete compiled images, including the entry adapters,
  stack reservations and [norm port](NormANN/Source/BuildQuery.lean#L51), with the
  programs proved correct in [`Source.uniform`](NormANN/Source/Correctness.lean#L20).

## Assumptions

Let $n,d,B$ be positive integers, $0<\varepsilon<1$, $k=\lceil 2/\varepsilon\rceil$
and $C=2^{55}$. The main theorem assumes $w\ge\max\{B,C\lceil\log_2(2ndk)\rceil\}$.

- Each coordinate of the $n$ data points and the query is $z\,2^{-B}$ with
  integer $|z|\le 2^{2B}$. [The encoding](NormANN/Spec.lean#L97-L116) uses a sign
  and three magnitude words per coordinate.
- The [norm and oracle](NormANN/Spec.lean#L11-L30) are fixed across both runs.
  The supplied coordinates satisfy $\|x\|_2/\sqrt d\le N(x)\le\|x\|_2$.
  On integer tuples with $\|t\|_\infty\le 2^b$, the oracle returns an integer
  $a(t)$ with $|a(t)-N(t)|\le 1$, where $b=32(30+\lceil\log_2(dk)\rceil)$.
- The probability is over a uniformly sampled random memory for Build.
  Query uses no fresh randomness.

## What the compiled programs guarantee

[`Shape.Implements`](NormANN/Spec.lean#L133-L148) separates two guarantees.

**Every answer is sound.** For every Build random image and every legal query,
a nonzero result identifies a data point at distance at most

$$
5\cdot 2^{46}\bigl(1+\lceil\log_4(4d)\rceil\bigr)k^2
\le C\,\varepsilon^{-2}\ln(2d).
$$

This holds even when the query has no neighbor within distance one.

**Success is per query.** For each fixed legal query with a neighbor within distance
one, the probability of a nonzero result is at least $99/100$. A single index
need not succeed simultaneously for all queries or for queries chosen adaptively.

[Both executions](NormANN/Spec.lean#L61-L95) halt within their budgets for every
random image. Memory accesses stay in bounds, oracle arguments stay in the
specified box and replies fit in signed words. Query cannot write to the first
$K$ words. Between runs, only that prefix must be preserved. All scratch and stack
memory may be replaced.

For $D=(2dk)^C$, the [worst-case bounds](NormANN/Spec.lean#L150-L158) are as follows.

| Resource | Build | Query |
| --- | --- | --- |
| Instructions, including the final halt | $\le n^{1+\varepsilon}D$ | $\le n^\varepsilon D$ |
| Ordinary memory in words | $\le n^{1+\varepsilon}D$ | $\le K+D$ |
| Random address range in words | $\le n^{1+\varepsilon}D$ | $0$ |
| Norm calls | At most the Build instruction count | At most the Query instruction count |

The [chosen-width theorem](NormANN/Source/Correctness.lean#L42) also bounds
[combined storage](NormANN/BitCost.lean#L6-L8) by
$(B+16384+m_B+m_Q)n^{1+\varepsilon}(2dk)^{4096}$ bits, where $m_B,m_Q$ are the
two program lengths. It uses [a concrete choice of word width](NormANN/StandardWidth.lean#L6-L13).

These are conservative mathematical bounds. The model charges one instruction
per norm request. Coordinate preparation, implementing the oracle, the bit cost
of word operations and execution on physical hardware are outside the proof.
