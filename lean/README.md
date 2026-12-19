# Approximate near-neighbor search in general norms

[`NormANN.verified`](NormANN/Finish.lean#L32) proves [`NormANN.Target`](NormANN/Spec.lean#L162-L170) in Lean 4. For fixed $0<\varepsilon<1$, two 16-register programs achieve $O(\varepsilon^{-2}\log(2d))$ approximation with $n^{1+\varepsilon}\operatorname{poly}(d)$ preprocessing and $n^\varepsilon\operatorname{poly}(d)$ query time.

The formalization covers the **unit-radius, word-RAM version** of the [general-norm result](../nns-log.tex#L102-L113). It assumes dyadic inputs in supplied coordinates and charges one instruction per norm request. The [chosen-width theorem](NormANN/BitSpace.lean#L104-L114) also bounds space in bits. Coordinate preparation, the bit cost of individual instructions and the implementation of the norm oracle are outside the proof.

* [Mathematical statements and assumptions](mathematical-statements.md) gives the three main theorems and numbered definitions in prose and formulas.
* [Lean statement reference](theorem-statement.md) pairs the quantifiers, input assumptions and guarantees with the corresponding declarations.
* [Program definitions](program-definitions.md) follows Build and Query from their entry points down to the instruction arrays.
* [Migration to C-like RamLang programs](ramlang-migration.md) tracks the planned source proofs, stack calls, resource bounds and checks for replacing the current programs.

## Follow the RamLang migration

The [shared numerical routines](NormANN/Source/Algorithm/Wide.lean) are written in a C-like language. Each module extends a checked function table. Calls to helpers use stack frames. [The module tests](NormANN/Source/Tests/Modules.lean) show how Build and Query can share a single handwritten definition. [The stack example](NormANN/Source/Tests/Carry.lean) proves a machine result and a stack-exhaustion case. [The oracle example](NormANN/Source/Tests/Oracle.lean) proves a source contract with two ordered requests. Its [external declaration](NormANN/Source/Algorithm/Oracle.lean) requires a port-aware compiler. The public theorems still use the original assembled programs during the migration.

After bootstrapping, run `./lean/source-report.sh` for the source line counts or `./lean/source-report.sh --list` for the definitions too. The report covers the migrated portion only. Lean collects the lines that contain tokens inside each function, including its header and closing brace. It counts shared functions once in the combined total. Comments, tests, proof code and the compiler are excluded.

## Verify the formalization

From the repository root, run

```sh
./lean/check.sh
```

The first run needs Bash, Git, curl, an internet connection and several GB of free disk space. The [script](check.sh) installs Elan if needed, selects [Lean 4.24.0](lean-toolchain) without changing your default toolchain, and fetches the [locked dependencies](lake-manifest.json) and the required mathlib cache. It runs from any working directory and reuses previous builds.

A successful run ends with `NormANN build and audit passed.` The checks include

1. Building [NormANN](NormANN.lean) with warnings treated as errors, including unfinished proofs using `sorry` or `admit`.
2. Checking that every local library file is imported. The [audit](Audit.lean) checks the transitive axioms of every declaration, including the vendored libraries. It allows only `propext`, `Classical.choice` and `Quot.sound`. The two program definitions must also be independent of `Classical.choice`.
3. Assembling Build and Query, checking for 7,441,672 and 4,913,880 instructions respectively, and verifying that each ends in a halt outside the norm port.

## Read the word-RAM assembly

Run `./lean/extract.sh` to generate `lean/Build.asm` and `lean/Query.asm`. These files list every instruction of [`Asm.buildProgram`](NormANN/BuildCode.lean#L8) and [`Asm.queryProgram`](NormANN/QueryCode.lean#L9). Each file starts at PC 0. A jump to PC `t` goes to **line `t + 1`**. The comments beginning with `#` mark loop heads. Run `grep -n '#' lean/Query.asm` from the repository root to see the query loops without opening the entire file.

| Instruction | Effect |
|---|---|
| `mov dst, x` | Copy a register or decimal immediate to `dst`. |
| `add`, `sub`, `mul`, `mod`, `shr` with operands `dst, x, y` | Compute on unsigned $w$-bit words. Arithmetic wraps modulo $2^w$. The shift is logical right and `mod` is remainder. |
| `load dst, [a]`, `store [a], x` | Read or write ordinary memory at word address `a`. |
| `rload dst, [a]` | Read word `a` of the fixed random image. Only Build uses this instruction. |
| `beq x, y, t`, `blt x, y, t`, `ble x, y, t` | Jump to absolute PC `t` if $x=y$, $x<y$, or $x\le y$, respectively. Otherwise advance one instruction. |
| `jmp t` | Jump to absolute PC `t`. |
| `norm` | Read $d$ consecutive signed words starting at the address in `r0`, put the signed oracle reply in `r0`, and advance one instruction. This is the [norm port](NormANN/Spec.lean#L58-L64). |
| `halt` | Stop with the result in `r0`. |

Both programs start with `r0..r4` holding $n,d,k,B,w$ and `r6..r15` zeroed. Build starts with `r5 = 0` and the [encoded dataset](NormANN/Spec.lean#L97-L103) at address zero. It returns the length of the retained prefix in words. Preserve that prefix, put its length in `r5`, and load the query at that address. Query returns a one-based point ID or zero for failure. Both runs use the same norm oracle.

Run `./lean/extract.sh --check` to verify a fresh export against [the committed SHA-256 checksums](assembly.sha256) and compare any local listings byte for byte. The extractor prints the instruction arrays and uses `isPort` to distinguish each `norm` from the final `halt`. The Lean proofs apply to the arrays. The text export is checked separately.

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

The Lean sources and statement guides come from `ann` at `d461177`. [CappedTrials.lean](CappedTrials.lean) contains the finite-law retry and amplification lemmas. The [vendored libraries](vendor) include the word RAM, RamLang and finite probability from `verifiable_algorithms` at `8001c32` and three GeneralNormANN modules from `nns_general_norm` at `1947a84`. They compile locally. The only changes to these libraries remove unused simplifier arguments.

## Guide to the proofs

[NormANN/Spec.lean](NormANN/Spec.lean) defines the target, including the machine oracle interface, instruction counts, write restrictions and input layout. [NormANN/Examples.lean](NormANN/Examples.lean) proves existence of admissible oracles and exactness of the integer max-norm example.

The [machine proofs](NormANN/Machine.lean) cover unique executions, memory framing, independence from a disabled random image and signed return safety. [The oracle integration test](NormANN/PortTest.lean) runs fixed assembled code for a singleton at the origin on a prepared grid argument, with its threshold supplied. It proves the five-instruction, one-call result and preserves ordinary memory. DistanceCode covers arbitrary point differences in the full programs.

The geometric proof can be checked independently of the machine. [Minimizer](NormANN/Minimizer.lean) proves quadratic growth and stability, [Energy](NormANN/Energy.lean) proves the dyadic estimates and [Embedding](NormANN/Embedding.lean) proves clipping and the finite random-anchor inequality. The public bounds are John.bounded, John.long, John.modulus and John.average.

[Grid](NormANN/Grid.lean) proves the floor-rounding, distance and normalization estimates from an arbitrary admissible oracle. Rounding negative inputs downward keeps the same unit error. The implementation specification uses a common integer denominator and the exact maximum as the scale.

The discrete subgradient proof uses [Hahn–Banach and a common supporting vector](NormANN/Support.lean), [the deterministic acceptance certificate](NormANN/Trial.lean), [finite averaging over coordinate fibers](NormANN/Gaps.lean), and [the mesh rounding estimate](NormANN/Objective.lean). The lemma GridTrial.failure bounds the rejection probability by 1/4. Tuning supplies the numerical parameters.

[Descent](NormANN/Descent.lean), [Optimizer](NormANN/Optimizer.lean), [Evaluate](NormANN/Evaluate.lean) and [Mesh](NormANN/Mesh.lean) verify the bounded solver. Config.accuracy proves both map guarantees for a tuned configuration. Config.evaluate_mesh proves the output mesh and Config.call_slots counts the full stencil including skipped trials. PaintCode verifies the corresponding machine budget.

[Tuning](NormANN/Tuning.lean) instantiates all accuracy hypotheses. With u = 30 + ⌈log₂(dk)⌉ and W = 2ᵘ, use b = 32u, P = W¹⁰, T = W¹⁴, 20u retries, M = W⁴ and output denominator 2^(29u+4). The proof gives W ≤ 2³¹dk. These conservative powers keep every mesh dyadic and prioritize the polynomial theorem over numerical efficiency.

[Parity](NormANN/Parity.lean), [SignedSquare](NormANN/SignedSquare.lean), [Midpoint](NormANN/Midpoint.lean) and [OneBit](NormANN/OneBit.lean) give a finite cut proof via the product of signs. The rank formula rounds midpoint ties upward. [Partition](NormANN/Partition.lean) and [Balance](NormANN/Balance.lean) instantiate the cut and prove Setup.Valid.near and Setup.Valid.balance, including the shared optimizer seed.

[Sampling](NormANN/Sampling.lean), [Rule](NormANN/Rule.lean), [TrialLaw](NormANN/TrialLaw.lean) and [Node](NormANN/Node.lean) verify the actual finite node law. One uniform index serves as center and cut anchor. Acceptance contains the balanced-cut event and the heavy-center event separately. Losing a witness requires a separating cut. No independence between these events is used. Each attempt masks a selector to the local bit count, with a retry if out of range. Exhaustion is charged as a loss.

[Tree](NormANN/Tree.lean), [Size](NormANN/Size.lean), [Survival](NormANN/Survival.lean) and [Forest](NormANN/Forest.lean) prove abstract soundness, the one-tree lower bound, 99/100 completeness, and size bounds. The inductive hypothesis works for each p with s p^k ≤ 1. All nodes at one depth share the same block. One fixed query visits a single node at that depth, determined by earlier blocks. This permits independent depth blocks and independent trees without a node-specific tape.

[Codec](NormANN/Codec.lean) and [Random](NormANN/Random.lean) verify a contiguous random-word layout. Setup.sample_read and Setup.forest_read give all offsets and masks. Setup.Valid.answers_ram derives soundness and fixed-query completeness under the uniform random memory law for the mathematical answer function. Shape.machines transfers this law to the assembled programs.

[Storage](NormANN/Storage.lean), [Records](NormANN/Records.lean), [Walk](NormANN/Walk.lean) and [Index](NormANN/Index.lean) give a compact reference layout, sign and three-limb decoding and the mathematical query over words. Setup.stored_build and Setup.lookup_correct work across arbitrary changes outside the retained prefix. Tree roots have a fixed stride. Preorder tags 0 through 3 denote failure, singleton, center and cut. A cut stores the size of its left subtree in words. A center only stores its remainder. The assembled programs use the fixed-stride layout in Placed instead.

[Polynomial](NormANN/Polynomial.lean) and [Arena](NormANN/Arena.lean) bound the allocated regions and prove disjointness. Build reserves two n-word ID buffers and 16n spare words. Its pending jobs occupy their future node records. Query uses neither buffer. Both reserve d words for the port and W³² scratch words. Shape.budget includes explicit instruction ceilings. BuildCost and QueryCode verify these ceilings.

[Growth](NormANN/Growth.lean), [Approximation](NormANN/Approximation.lean) and [Width](NormANN/Width.lean) prove that the budget meets every numerical bound and has sufficient word width. [Reduction](NormANN/Reduction.lean) proves that any fixed Build and Query programs meeting Shape.BuildSpec and Shape.QuerySpec give the full public Target. Finish composes the two concrete machine proofs directly for the fixed-stride layout.

[IntObjective](NormANN/IntObjective.lean), [IntTrial](NormANN/IntTrial.lean), [IntSolve](NormANN/IntSolve.lean) and [IntCut](NormANN/IntCut.lean) give executable integer definitions of the objective, grid trial, projected solver, midpoint cut and distance tests. IntMap.paint_eq and IntMap.within_eq prove exact agreement for every seed and argument with positive radius. The next layer verifies the fixed-width operations against these integer formulas.

[Wide](NormANN/Wide.lean), [Shift](NormANN/Shift.lean), [WideWord](NormANN/WideWord.lean), [WideInput](NormANN/WideInput.lean) and [Quotient](NormANN/Quotient.lean) implement wide signed linear expressions as five signed coefficients in radix 2^⌊w/2⌋. Signed comparisons use four carries. Bounded signed floor division uses b+2 bisection rounds. The proofs establish functional agreement of word operations under explicit range hypotheses, including odd widths and B = w.

[Range](NormANN/Range.lean) gives a coefficient bound preserved by modular arithmetic. [WordGrid](NormANN/WordGrid.lean) and [WordDistance](NormANN/WordDistance.lean) apply it to the wide scale, signed grid division, oracle call, distance tests and normalization denominator. The internal sufficient width is 16384 times the address bit count. The public theorem's constant covers it.

[Domain](NormANN/Domain.lean), [WordObjective](NormANN/WordObjective.lean), [WordTrial](NormANN/WordTrial.lean), [Projection](NormANN/Projection.lean), [WordRun](NormANN/WordRun.lean), [WordMark](NormANN/WordMark.lean) and [WordColor](NormANN/WordColor.lean) verify the numerical word operations for all scales. Wide.color_eq gives the same bit as Setup.paint, including midpoint ties and aborts. The following assembly proofs cover the loops, parameters, address arithmetic and norm port.

[Assembly](NormANN/Assembly.lean), [Instruction](NormANN/Instruction.lean) and [Control](NormANN/Control.lean) prove a block assembler for the 16-register machine with the norm port. RunsBlock.finish converts a compositional time proof into Runs with all accesses checked and the final halt charged.

[Counter](NormANN/Counter.lean), [Arithmetic](NormANN/Arithmetic.lean) and [Generator](NormANN/Generator.lean) give the assembled setup program. Asm.generate_run verifies at most 1024(⌈log₂ n⌉+dk+1) instructions, no memory effects, and the output registers in Asm.params. Asm.params_read proves all returned values fit. Internally, additions and multiplications are modular. Every information-sensitive comparison, division or shift in setup has its range checked.

[Schedule](NormANN/Schedule.lean) verifies a cached stencil and an accumulating implementation of the optimizer. Sched.batch_eq proves exact agreement, including early exits, and bounds the number of normalization and objective calls by 1+(2d+1)LTA₀. Sched.bounds bounds the seed and calls by W^19, scalar workspace by W^3 and the scalar visit budget by W^22 for W = base d k. The following proofs cover execution and space for the assembled loops.

[Expr](NormANN/Expr.lean) and [ExprProof](NormANN/ExprProof.lean) compile word expressions, guarded reads, local variables and conditionals. Exp.run proves the register, memory and cost invariants. Path and RunsBlock track oracle calls separately from instructions.

[Command](NormANN/Command.lean) and [While](NormANN/While.lean) prove the translations of assignment, write, random read, norm call, branch and loop. Each unit of Run allows 2^32 instructions, with a separate oracle counter. Run.call requires a valid buffer and checks the physical memory read by the port.

[Circuit](NormANN/Circuit.lean), [Divide](NormANN/Divide.lean), [Coordinates](NormANN/Coordinates.lean), [Counted](NormANN/Counted.lean) and [Scan](NormANN/Scan.lean) assemble the five-coefficient arithmetic and prove the signed bisection and maximum-coordinate scan. The code preserves lower-numbered locals and all ordinary data. For the signed shifts, in-place inversion avoids extra registers for nested carries.

[Buffer](NormANN/Buffer.lean) and [DistanceCode](NormANN/DistanceCode.lean) verify computation and storage of every quotient, the norm request and both uses of the result. check_run proves the comparison for multipliers up to 5. normalize_run proves exact agreement with the word denominator. Both blocks use one call.

[ObjectiveCode](NormANN/ObjectiveCode.lean) and [Stencil](NormANN/Stencil.lean) implement the objective and prove that the center and all neighbors use legal oracle inputs. The perturbation is recovered from the stored draw at each coordinate, so there is no auxiliary perturbed-vector array. eval_run charges one request.

[Axis](NormANN/Axis.lean) and [AttemptCode](NormANN/AttemptCode.lean) assemble the center and per-axis checks. attempt_run proves agreement with Wide.attempt, including the gradient array on acceptance, and a charge of at most 1+2d calls. Only one forward difference per axis needs to survive the scan.

[Retry](NormANN/Retry.lean), [Overwrite](NormANN/Overwrite.lean) and [Advance](NormANN/Advance.lean) verify first-success retries, in-place vector updates and projection. advance_run charges at most 20u(1+2d) requests and preserves the seed and lower data. Active.next reestablishes the box invariant for each new iterate.

[Iterations](NormANN/Iterations.lean) and [ScaleCode](NormANN/ScaleCode.lean) prove scale_run from an arbitrary initial scratch image. It zeroes two vectors, runs at most T iterations, advances the draw address by a full block even after early success, and returns an abort flag or the sum required by the word solver.

[Marks](NormANN/Marks.lean), [SeedCode](NormANN/SeedCode.lean), [OneLevel](NormANN/OneLevel.lean), [ParityCode](NormANN/ParityCode.lean) and [PaintCode](NormANN/PaintCode.lean) verify the assembled cut evaluator. paint_run proves the result on stored samples, including the all-zero fallback on abort. The code uses three d-word vectors and one d-word oracle buffer in addition to the 256 locals. numerical_time bounds both numerical routines by W^20 command units, or 2^32 W^20 instructions. The cut uses at most 1+(2d+1)LTA₀ requests.

[Copy](NormANN/Copy.lean) certifies a direct random-to-ordinary copy of a sample. copy_sample gives the exact decoding equation and a write frame. The evaluator uses fixed scratch, no machine call stack and no random reads. The integration proof uses a representation that admits all spare bits of each sample, since truncation only matters when reading it.

[Spill](NormANN/Spill.lean) and [Launch](NormANN/Launch.lean) connect both entry points to the evaluator. launch establishes the virtual store from the input memory, composes the actual programs, reads out slot 15 and charges the final halt. launch_cost puts this overhead inside the instruction budget.

[Placed](NormANN/Placed.lean), [QueryEnv](NormANN/QueryEnv.lean), [QBranch](NormANN/QBranch.lean) and [QPath](NormANN/QPath.lean) verify the machine path loop against Setup.search. The integrated layout uses stride-word records with the left child immediately following a fork and an absolute right pointer on a cut. Placed allows arbitrary spare bits. The earlier compact preorder codec is an independent reference implementation.

[QForest](NormANN/QForest.lean) and [QueryCode](NormANN/QueryCode.lean) verify the query program. Asm.query_machine proves the assembled query for every valid placed index of the bounded depth. It pays setup and halt costs, has zero random-word allowance, protects the entire index, and returns the first forest answer or zero. The path induction covers empty and exhausted records, leaf rejection, rejected centers, both cut directions and failure of every tree. Missing center children require no read.

[Rows](NormANN/Rows.lean) and [Scatter](NormANN/Scatter.lean) prove stable filtering of ordered ID lists. scatter_run preserves the input, writes only the exact output interval below evaluator scratch, and supplies its end address. This permits consecutive child intervals and alternating source and destination buffers.

[Children](NormANN/Children.lean), [Builder](NormANN/Builder.lean), [Judge](NormANN/Judge.lean), [Split](NormANN/Split.lean) and [Decide](NormANN/Decide.lean) implement a candidate test with one center scan and, if needed, two cut scans. decide_run verifies the heavy and balance thresholds with integer counts, center priority, and both output lists on acceptance.

[Mask](NormANN/Mask.lean), [DrawCode](NormANN/DrawCode.lean) and [NodeCode](NormANN/NodeCode.lean) verify the fixed local mask, addressed selector and sample, and capped node loop. node_run proves exact agreement with Setup.node for each block, including exhaustion. It specifies the allowed sample and destination writes even on rejection.

[Deposit](NormANN/Deposit.lean), [Zone](NormANN/Zone.lean) and [Job](NormANN/Job.lean) verify bounded record allocation, pending-job reads and terminal writes. The construction stack uses five words in each pending record. These hold source, destination, count, random address and the next pending address. A size-s job reserves max(1,4s−1) records, including its children.

[ForkCode](NormANN/ForkCode.lean), [Push](NormANN/Push.lean) and [Traversal](NormANN/Traversal.lean) verify the fork header, both queued jobs and composition of the depth-first traversal. The left subtree preserves its pending sibling's job and ID list. The right subtree preserves the completed left subtree. Both children use the same next-depth random block.

[GrowCode](NormANN/GrowCode.lean) proves grow_run. Starting from a queued job of size s and t available levels, the loop visits exactly the required subtrees and reaches the incoming continuation. Its bound is ((3t + 1)s + 1) times a local price, using linear scan cost and the disjointness of child lists.

[TreeStart](NormANN/TreeStart.lean) and [BuildForest](NormANN/BuildForest.lean) verify the ID initialization, root job and outer loop. tree_random matches every tree, depth and trial address to the finite random image. forest_run preserves the dataset and all completed trees and produces Indexed for the exact forest on that image.

[BuildCost](NormANN/BuildCost.lean) and [BuildCode](NormANN/BuildCode.lean) verify the preprocessing program. Asm.build_machine proves execution of the assembled preprocessing program for every random image. It returns the retained length in register zero and a placed index in memory. The instruction bound includes startup, all oracle requests, initialization of each tree, rejected trials, traversal, result delivery and halt.

[Finish](NormANN/Finish.lean) proves Shape.machines and NormANN.verified. The proof composes both machine runs for every valid input memory and every preprocessing image. It transfers fixed-query completeness and unconditional soundness to the same result that Query returns in register zero.
