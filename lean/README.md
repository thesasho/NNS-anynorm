# Approximate near-neighbor search in general norms

[`NormANN.verified`](NormANN/Finish.lean#L15) proves [`NormANN.Target`](NormANN/Spec.lean#L162-L170) in Lean 4. For fixed $0<\varepsilon<1$, two 16-register programs achieve $O(\varepsilon^{-2}\log(2d))$ approximation with $n^{1+\varepsilon}\operatorname{poly}(d)$ preprocessing and $n^\varepsilon\operatorname{poly}(d)$ query time.

The formalization covers the **unit-radius, word-RAM version** of the [general-norm result](../nns-log.tex#L102-L113). It assumes dyadic inputs in supplied coordinates and charges one instruction per norm request. The [chosen-width theorem](NormANN/BitSpace.lean#L12-L22) also bounds space in bits. Coordinate preparation, the bit cost of individual instructions and the implementation of the norm oracle are outside the proof.

* [Mathematical statements and assumptions](mathematical-statements.md) gives the three main theorems and numbered definitions in prose and formulas.
* [Lean statement reference](theorem-statement.md) pairs the quantifiers, input assumptions and guarantees with the corresponding declarations.
* [Program definitions](program-definitions.md) follows Build and Query from their entry points down to the instruction arrays.
* [Source size and stack usage](source-lines.md) gives the line counts and stack reservations. The [migration log](ramlang-migration.md) records all 21 milestones and their checks.

## Read the algorithm

Open [**BuildQuery.lean**](NormANN/Source/BuildQuery.lean) for the complete C-like listing in one file. Jump to [`build(ctx)`](NormANN/Source/BuildQuery.lean#L666), [`query(ctx)`](NormANN/Source/BuildQuery.lean#L731) or the [norm port routine](NormANN/Source/BuildQuery.lean#L43-L59). At the end, [`Listing.correct`](NormANN/Source/BuildQuery.lean#L791) proves the guarantee for the programs compiled from this listing.

Lean checks that the listing and the [individual modules](NormANN/Source/Algorithm) produce identical function tables and word-RAM programs. The 53 declarations occupy 571 C-like source lines, counting shared code once. Each linked program contains one body per included function. Every call uses a stack frame, including calls to the [external norm oracle](NormANN/Source/Algorithm/Oracle.lean). The compiler never inlines a function.

| Phase | Source lines with shared code | Functions | Stack words | Assembly |
|---|---:|---:|---:|---|
| Build | 526 | 50 | 345 | [6,340 instructions](Build.asm) |
| Query | 412 | 38 | 244 | [5,015 instructions](Query.asm) |

After bootstrapping, run `./lean/source-report.sh --list` to read the complete algorithm in dependency order. Omit `--list` for just the counts and source locations. The report counts lines containing tokens, including headers, closing braces and the external declaration. It counts the 367 shared lines once in the combined total. Comments, tests, proofs and the compiler are excluded.

## Verify the formalization

From the repository root, run

```sh
./lean/check.sh
```

The first run needs Bash, Git, curl, `sha256sum`, `cmp`, an internet connection and several GB of free disk space. The [script](check.sh) installs Elan if needed, selects [Lean 4.24.0](lean-toolchain) without changing your default toolchain, and fetches the [locked dependencies](lake-manifest.json) and the required mathlib cache. It runs from any working directory and reuses previous builds.

A successful run ends with `NormANN build and audit passed.` The checks include

1. Building [NormANN](NormANN.lean) with warnings treated as errors, including unfinished proofs using `sorry` or `admit`.
2. Checking that every local library file is imported. The [audit](Audit.lean) checks the transitive axioms of every declaration, including the vendored libraries. It allows only `propext`, `Classical.choice` and `Quot.sound`. The two program definitions must also be independent of `Classical.choice`.
3. Running the [execution fixtures](NormANN/Source/Tests), checking the [stack calls and returns](NormANN/Source/Proof/Inspection.lean), and confirming that the public proofs use these exact programs.
4. Printing the [source report](source-lines.md) and comparing fresh assembly exports with the committed listings and [SHA-256 digests](assembly.sha256).

## Read the word-RAM assembly

Run `./lean/extract.sh` to regenerate [Build.asm](Build.asm) and [Query.asm](Query.asm) from [`Source.buildProgram`](NormANN/Source/Proof/BuildImage.lean#L10-L12) and [`Source.queryProgram`](NormANN/Source/Proof/QueryImage.lean#L10-L12). PC 0 is line 1. A jump to PC `t` goes to **line `t + 1`**. Comments label functions, frame sizes, calls, the norm port and the public entry adapters. Run `grep -n '  fn ' lean/Query.asm` for a function index.

| Instruction | Effect |
|---|---|
| `mov dst, x` | Copy a register or decimal immediate to `dst`. |
| `add`, `sub`, `mul`, `mod`, `shr` with operands `dst, x, y` | Compute on unsigned $w$-bit words. Arithmetic wraps modulo $2^w$. The shift is logical right and `mod` is remainder. |
| `load dst, [a]`, `store [a], x` | Read or write ordinary memory at word address `a`. |
| `rload dst, [a]` | Read word `a` of the fixed random image. Only Build uses this instruction. |
| `beq x, y, t`, `blt x, y, t`, `ble x, y, t` | Jump to absolute PC `t` if $x=y$, $x<y$, or $x\le y$, respectively. Otherwise advance one instruction. |
| `bne x, y, t` | Jump to `t` if the words differ. |
| `call r3, t` | Save the next PC in `r3` and jump to `t`. |
| `jmpr r3` | Jump to the PC in `r3` after restoring the caller’s frame. |
| `jmp t` | Jump to absolute PC `t`. |
| `norm` | Read $d$ consecutive signed words starting at the address in `r0`, put the signed oracle reply in `r0`, and advance one instruction. This is the [norm port](NormANN/Spec.lean#L58-L64). |
| `halt` | Stop with the result in `r0` on success. Stack exhaustion sets `r5 = 2` and halts. The proved bounds exclude exhaustion on legal inputs. |

Both programs start with `r0..r4` holding $n,d,k,B,w$ and `r6..r15` zeroed. Build starts with `r5 = 0` and the [encoded dataset](NormANN/Spec.lean#L97-L103) at address zero. It returns the length of the retained prefix in words. Preserve that prefix, put its length in `r5`, and load the query at that address. Query returns a one-based point ID or zero for failure. Both runs use the same norm oracle.

Run `./lean/extract.sh --check` to verify both listings byte for byte. Lean proves theorems about the arrays. The [exporter](NormANN/Source/Assembly.lean) uses `isPort` to print the marked halt as `norm`. See the [calling convention and norm stub](program-definitions.md#stack-calls-and-the-norm-port) for the use of `r0` inside a call.

## What the theorem guarantees

For $n,d\ge 1$, $0<\varepsilon<1$ and $k=\lceil 2/\varepsilon\rceil$, the index accepts a general norm in supplied coordinates satisfying $\lVert x\rVert_2/\sqrt d\le N(x)\le\lVert x\rVert_2$. The oracle is one deterministic function satisfying $|a(t)-N(t)|\le1$ for every integer tuple with $\lVert t\rVert_\infty\le2^b$. Here $b=32(30+\lceil\log_2(dk)\rceil)$. By homogeneity, dividing the argument and reply by $2^b$ gives additive error at most $2^{-b}$ on the grid. Each request costs one step in addition to the instructions that prepare and use its argument.

* Every returned ID has distance at most $5\cdot2^{46}(1+\lceil\log_4(4d)\rceil)k^2=O(\varepsilon^{-2}\log(2d))$, even off promise. Zero signals failure. Other responses are one-based input indices.
* For each fixed query with a neighbor at distance at most one, preprocessing yields an answer with probability at least $99/100$. The proof permits duplicate data points. Query uses no randomness and protects the retained prefix. All other memory may change between Build and Query.
* Data and query coordinates are $z2^{-B}$ with $|z|\le2^{2B}$ and $1\le B\le w$. Four words encode one coordinate. The sufficient width is $w\ge C\lceil\log_2(2ndk)\rceil$ in addition to $w\ge B$. Addressing accounts for the dependence on $n$. The programs receive the integer parameters, including $k$ and $w$.
* The theorem assumes a uniform random word image at preprocessing and access to the same accurate oracle at both stages. It has no abstract algorithm or compilation hypotheses. The success probability is per fixed query. The proof does not give a simultaneous guarantee for adaptive queries.

Let $W=2^{30+\lceil\log_2(dk)\rceil}$, $F=7\cdot2^{\lceil\lceil\log_2 n\rceil/k\rceil}$, $H=4096\lceil\log_2 n\rceil+1$, $T=FHW^{128}$ and $K=4dn+4nF(3+\text{sampleWords}(d,k))$. The [budget](NormANN/Arena.lean) and [growth estimates](NormANN/Growth.lean) give $T\le n^\varepsilon(2dk)^{4096}$. These are conservative proof bounds. The construction is computationally expensive even for small parameters.

| Worst-case resource | Build | Query |
|---|---|---|
| Instructions including oracle calls | $nT$ | $T$ |
| Oracle calls, also bounded separately for the evaluator | $\le nT$ | $\le T$ |
| Peak ordinary memory in words | $K+18n+d+W^{32}$ | $K+5d+W^{32}$ |
| Random address range in words | $FH\cdot\text{trialCap}(k)(1+\text{sampleWords}(d,k))$ | $0$ |

The retained index occupies $K$ words, including the data. The ordinary memory limits include scratch and input. The 16 registers and fixed code occupy constant additional space. [Random.lean](NormANN/Random.lean) defines sampleWords. The bound on the random address range counts unused draws too.

### Space in bits

[Shape.standard_width](NormANN/BitSpace.lean) chooses a width for any positive $B$. Write $m_B,m_Q$ for the fixed program sizes. A sufficient choice is

$$
w=\max\{B,m_B,m_Q,16384\lceil\log_2(2ndk)\rceil\}.
$$

The combined size of both ordinary memories, the full reserved random image and 16 registers is at most

$$
(B+16384+m_B+m_Q)\,n^{1+\varepsilon}(2dk)^{4096}
$$

bits. This even counts the retained prefix twice. The proof uses the sharper memory bound proportional to $nF$, so the logarithmic factor for word width fits in the time estimate's factor $H$. The theorem charges one word-RAM instruction per elementary operation. It establishes a space bound in bits without modeling the bit-level running time of a word instruction.

## Sources

The Lean sources and statement guides come from `ann` at `d461177`. [CappedTrials.lean](CappedTrials.lean) contains the finite-law retry and amplification lemmas. The [vendored libraries](vendor) include the word RAM, RamLang and finite probability from `verifiable_algorithms` at `8001c32` and three GeneralNormANN modules from `nns_general_norm` at `1947a84`. They compile locally. The [frontend and proof tools](ramlang-migration.md#m01--bring-in-the-c-like-frontend) use the same pinned RamLang revision. The [local compiler extensions](NormANN/Source/Compiler) implement shared source modules, stack checks, the norm port and the public entry convention.

## Guide to the proofs

[NormANN/Spec.lean](NormANN/Spec.lean) defines the target, including the machine oracle interface, instruction counts, write restrictions and input layout. [NormANN/Examples.lean](NormANN/Examples.lean) proves existence of admissible oracles and exactness of the integer max-norm example.

The [machine proofs](NormANN/Machine.lean) cover unique executions, memory framing, independence from a disabled random image and signed return safety. [The oracle integration test](NormANN/PortTest.lean) runs fixed assembled code for a singleton at the origin on a prepared grid argument, with its threshold supplied. It proves the five-instruction, one-call result and preserves ordinary memory. [Measure](NormANN/Source/Proof/Measure.lean) covers arbitrary point differences in the full programs.

The geometric proof can be checked independently of the machine. [Minimizer](NormANN/Minimizer.lean) proves quadratic growth and stability, [Energy](NormANN/Energy.lean) proves the dyadic estimates and [Embedding](NormANN/Embedding.lean) proves clipping and the finite random-anchor inequality. The public bounds are John.bounded, John.long, John.modulus and John.average.

[Grid](NormANN/Grid.lean) proves the floor-rounding, distance and normalization estimates from an arbitrary admissible oracle. Rounding negative inputs downward keeps the same unit error. The implementation specification uses a common integer denominator and the exact maximum as the scale.

The discrete subgradient proof uses [Hahn–Banach and a common supporting vector](NormANN/Support.lean), [the deterministic acceptance certificate](NormANN/Trial.lean), [finite averaging over coordinate fibers](NormANN/Gaps.lean), and [the mesh rounding estimate](NormANN/Objective.lean). The lemma GridTrial.failure bounds the rejection probability by 1/4. Tuning supplies the numerical parameters.

[Descent](NormANN/Descent.lean), [Optimizer](NormANN/Optimizer.lean), [Evaluate](NormANN/Evaluate.lean) and [Mesh](NormANN/Mesh.lean) verify the bounded solver. Config.accuracy proves both map guarantees for a tuned configuration. Config.evaluate_mesh proves the output mesh and Config.call_slots counts the full stencil including skipped trials. [Paint](NormANN/Source/Proof/Paint.lean) verifies the corresponding source routine.

[Tuning](NormANN/Tuning.lean) instantiates all accuracy hypotheses. With u = 30 + ⌈log₂(dk)⌉ and W = 2ᵘ, use b = 32u, P = W¹⁰, T = W¹⁴, 20u retries, M = W⁴ and output denominator 2^(29u+4). The proof gives W ≤ 2³¹dk. These conservative powers keep every mesh dyadic and prioritize the polynomial theorem over numerical efficiency.

[Parity](NormANN/Parity.lean), [SignedSquare](NormANN/SignedSquare.lean), [Midpoint](NormANN/Midpoint.lean) and [OneBit](NormANN/OneBit.lean) give a finite cut proof via the product of signs. The rank formula rounds midpoint ties upward. [Partition](NormANN/Partition.lean) and [Balance](NormANN/Balance.lean) instantiate the cut and prove Setup.Valid.near and Setup.Valid.balance, including the shared optimizer seed.

[Sampling](NormANN/Sampling.lean), [Rule](NormANN/Rule.lean), [TrialLaw](NormANN/TrialLaw.lean) and [Node](NormANN/Node.lean) verify the actual finite node law. One uniform index serves as center and cut anchor. Acceptance contains the balanced-cut event and the heavy-center event separately. Losing a witness requires a separating cut. No independence between these events is used. Each attempt masks a selector to the local bit count, with a retry if out of range. Exhaustion is charged as a loss.

[Tree](NormANN/Tree.lean), [Size](NormANN/Size.lean), [Survival](NormANN/Survival.lean) and [Forest](NormANN/Forest.lean) prove abstract soundness, the one-tree lower bound, 99/100 completeness, and size bounds. The inductive hypothesis works for each p with s p^k ≤ 1. All nodes at one depth share the same block. One fixed query visits a single node at that depth, determined by earlier blocks. This permits independent depth blocks and independent trees without a node-specific tape.

[Codec](NormANN/Codec.lean) and [Random](NormANN/Random.lean) verify a contiguous random-word layout. Setup.sample_read and Setup.forest_read give all offsets and masks. Setup.Valid.answers_ram derives soundness and fixed-query completeness under the uniform random memory law for the mathematical answer function. Shape.machines transfers this law to the assembled programs.

[Storage](NormANN/Storage.lean), [Records](NormANN/Records.lean), [Walk](NormANN/Walk.lean) and [Index](NormANN/Index.lean) give a compact reference layout, sign and three-limb decoding and the mathematical query over words. Setup.stored_build and Setup.lookup_correct work across arbitrary changes outside the retained prefix. Tree roots have a fixed stride. Preorder tags 0 through 3 denote failure, singleton, center and cut. A cut stores the size of its left subtree in words. A center only stores its remainder. The compiled programs use the [fixed-stride layout](NormANN/Source/Proof/Records.lean) with absolute right-child addresses.

[Polynomial](NormANN/Polynomial.lean) and [Arena](NormANN/Arena.lean) bound the allocated regions and prove disjointness. Build reserves two n-word ID buffers and 16n spare words. Its pending jobs occupy their future node records. Query uses neither buffer. Both reserve d words for the port and W³² scratch words. Shape.budget includes explicit instruction ceilings. [BuildTime](NormANN/Source/Proof/BuildTime.lean) and [QueryEntry](NormANN/Source/Proof/QueryEntry.lean) account for the compiled instruction costs.

[Growth](NormANN/Growth.lean), [Approximation](NormANN/Approximation.lean) and [Width](NormANN/Width.lean) prove that the budget meets every numerical bound and has sufficient word width. [Reduction](NormANN/Reduction.lean) proves that any fixed Build and Query programs meeting Shape.BuildSpec and Shape.QuerySpec give the full public Target. [Compose](NormANN/Source/Proof/Compose.lean) combines the two machine runs through the fixed-stride representation.

[IntObjective](NormANN/IntObjective.lean), [IntTrial](NormANN/IntTrial.lean), [IntSolve](NormANN/IntSolve.lean) and [IntCut](NormANN/IntCut.lean) give executable integer definitions of the objective, grid trial, projected solver, midpoint cut and distance tests. IntMap.paint_eq and IntMap.within_eq prove exact agreement for every seed and argument with positive radius. The next layer verifies the fixed-width operations against these integer formulas.

[Wide](NormANN/Wide.lean), [Shift](NormANN/Shift.lean), [WideWord](NormANN/WideWord.lean), [WideInput](NormANN/WideInput.lean) and [Quotient](NormANN/Quotient.lean) implement wide signed linear expressions as five signed coefficients in radix 2^⌊w/2⌋. Signed comparisons use four carries. Bounded signed floor division uses b+2 bisection rounds. The proofs establish functional agreement of word operations under explicit range hypotheses, including odd widths and B = w.

[Range](NormANN/Range.lean) gives a coefficient bound preserved by modular arithmetic. [WordGrid](NormANN/WordGrid.lean) and [WordDistance](NormANN/WordDistance.lean) apply it to the wide scale, signed grid division, oracle call, distance tests and normalization denominator. The internal sufficient width is 16384 times the address bit count. The public theorem's constant covers it.

[Domain](NormANN/Domain.lean), [WordObjective](NormANN/WordObjective.lean), [WordTrial](NormANN/WordTrial.lean), [Projection](NormANN/Projection.lean), [WordRun](NormANN/WordRun.lean), [WordMark](NormANN/WordMark.lean) and [WordColor](NormANN/WordColor.lean) verify the numerical word operations for all scales. Wide.color_eq gives the same bit as Setup.paint, including midpoint ties and aborts.

## From source to executions

The [program guide](program-definitions.md) pairs each algorithm module with its contracts. The main proof steps are grouped below.

| Step | Lean sources |
|---|---|
| Check shared functions, calls and peak frames | [Modules](NormANN/Source/Compiler/Modules.lean), [CallSites](NormANN/Source/Compiler/CallSites.lean), [Stack](NormANN/Source/Compiler/Stack.lean) |
| Simulate source operations and oracle calls | [PortContract](NormANN/Source/Compiler/PortContract.lean), [PortStub](NormANN/Source/Compiler/PortStub.lean), [PortSimulation](NormANN/Source/Compiler/PortSimulation.lean), [PortTransfer](NormANN/Source/Compiler/PortTransfer.lean) |
| Establish entry conditions and disjoint memory | [Layout](NormANN/Source/Proof/Layout.lean), [Bootstrap](NormANN/Source/Proof/Bootstrap.lean), [Public](NormANN/Source/Proof/Public.lean) |
| Prove Build produces a retained forest | [BuildForest](NormANN/Source/Proof/BuildForest.lean), [BuildImage](NormANN/Source/Proof/BuildImage.lean), [BuildMachine](NormANN/Source/Proof/BuildMachine.lean) |
| Prove Query returns the answer on that forest | [Lookup](NormANN/Source/Proof/Lookup.lean), [QueryImage](NormANN/Source/Proof/QueryImage.lean), [QueryMachine](NormANN/Source/Proof/QueryMachine.lean) |
| Transfer probability and resource bounds to the public theorems | [Correctness](NormANN/Source/Correctness.lean), [Finish](NormANN/Finish.lean), [BitSpace](NormANN/BitSpace.lean) |

### Historical comparison

The [earlier block assembler](legacy-program-definitions.md) and [its theorems](NormANN/Legacy.lean) remain available for comparison. Run `./lean/legacy-extract.sh` to generate the large historical listings under `lean/legacy/` or `./lean/legacy-extract.sh --check` to verify their [digests](legacy/assembly.sha256).
