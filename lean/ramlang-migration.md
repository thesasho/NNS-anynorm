# Migrating NormANN to stack-based RamLang

**Goal.** A reader can follow Build and Query in a short, shared C-like source tree. Lean proves that those exact sources compile to two fixed 16-register programs satisfying [`NormANN.Target`](NormANN/Spec.lean) and the [chosen-width theorem](NormANN/BitSpace.lean). Every function invocation uses a real frame in ordinary word-RAM memory. There is no inlining.

**Status.** M00–M20 are complete. [Build](NormANN/Source/Algorithm/Build.lean) and [Query](NormANN/Source/Algorithm/Query.lean) are the public programs. See the [program guide](program-definitions.md) for the implemented modules, [source report](source-lines.md) for line counts, and [Legacy](NormANN/Legacy.lean) for comparison. Paths are relative to `lean/`. The milestone descriptions below retain the original requirements and proposed names.

## What counts as success

1. **Small readable source.** Measure handwritten C-like lines, counting shared routines once. Prefer a named helper, a loop or an explicit local when that removes repetition. Keep all algorithm decisions, constants and loops visible in the source. Assembly length has no optimization target.
2. **Stack calls everywhere.** This includes entry functions, leaf arithmetic, calls in expressions, discarded results, calls in tail position and the helper that issues a norm request. Each linked image emits one body per included function. No register-only backend, call-site body expansion, tail jumps or special fast path for leaves. Machine primitives such as `+`, `load`, `store` and `random` are language operations. A user-defined function always goes through the calling convention.
3. **The same public guarantees.** Preserve the interface, oracle assumptions, fixed-query probability, approximation, time and space bounds. Prove costs for the executed instructions of the generated programs, including all stack traffic. Large fixed constants are acceptable.
4. **One checkout.** All project sources, language extensions, proofs, tests and generation tools live here. Keep the pinned Lean and Mathlib dependencies. A clean checkout can bootstrap them with [`check.sh`](check.sh). It must never need a sibling checkout, custom `LEAN_PATH`, prebuilt local library, symlink to another project or an untracked generated source.

## Work queue

Start each item from a passing tree. Tick a box only after its exit test and the [common checks](#checks-for-every-milestone) pass. The ordering below is a sequential implementation path. The dependency column also identifies independent work.

| Done | ID | Deliverable | Requires |
|---|---|---|---|
| [x] | M00 | Record the baseline and verify RamLang compatibility | — |
| [x] | M01 | Vendor and audit the missing frontend and proof tools | M00 |
| [x] | M02 | Shared source modules and a source line report | M01 |
| [x] | M03 | Checked stack calls, frame bounds and a verified arithmetic example | M02 |
| [x] | M04 | Source contracts for memory, randomness and the norm oracle | M03 |
| [x] | M05 | Verified port-aware compiler and ordinary stack call to `norm` | M04 |
| [x] | M06 | Parameter computation in the source language | M03 |
| [x] | M07 | Public entry adapters, bootstrapping and memory partition | M05, M06 |
| [x] | M08 | Wide arithmetic, coordinate decoding and signed division | M03, M04 |
| [x] | M09 | Scan, norm buffer, distance and normalization | M07, M08 |
| [x] | M10 | Objective, stencil and one gradient attempt | M09 |
| [x] | M11 | Retries, iteration, projection and cut evaluation | M10 |
| [x] | M12 | Shared retained-index representation and Query path | M11 |
| [x] | M13 | Complete compiled Query and its machine theorem | M12 |
| [x] | M14 | Stable ID filtering and split selection | M11, M12 |
| [x] | M15 | Sampling and capped node construction | M14 |
| [x] | M16 | Pending jobs and iterative tree construction | M15 |
| [x] | M17 | Complete compiled Build and its machine theorem | M13, M16 |
| [x] | M18 | Uniform resource bounds and both end-to-end theorems | M13, M17 |
| [x] | M19 | Audit, source report and assembly export for the new pair | M18 |
| [x] | M20 | Switch the public programs and verify a clean checkout | M19 |

## Source and proof organization

Keep the existing geometry, probability, integer algorithm and fixed-width specifications. Replace the proofs that manually assemble each algorithm block with source contracts. The compiler proof handles registers, saved links, PC arithmetic and instruction templates once.

| Path | Contents |
|---|---|
| `vendor/RamLang/` | Pinned generic language, checker, stack compiler, simulation, logic and DSL |
| `NormANN/Source/Compiler/` | Local module linking, call certificates, oracle semantics, port-aware simulation and entry adapters |
| `NormANN/Source/Algorithm/` | C-like function definitions and their module declarations only |
| `NormANN/Source/Proof/` | Source contracts grouped like the algorithms, loop invariants and resource proofs |
| `NormANN/Source/Tests/` | Small executable fixtures, diagnostics and call-layout regressions |
| `NormANN/Source/{Programs,Correctness}.lean`, `NormANN/{Finish,BitSpace}.lean` | Final linkage, machine executions and public results |

For each routine, establish the following chain.

1. The DSL elaborates to a checked function in the linked function table. Prove the lookup for that particular definition. Prove successful compilation of each actual entry program. A fallback branch of a Lean definition can never serve as a compilation certificate.
2. Given the input representation, available stack, oracle and random image, prove a terminating **source** derivation. State the returned word, modified intervals, preserved data, permitted accesses, oracle requests, instruction allowance and additional live stack. The proof may use a supplied invariant or a previously proved helper contract.
3. Transfer the derivation to the generated code by a generic simulation theorem. Compose the charged adapter and final halt to obtain [`Exec` and `Runs`](NormANN/Spec.lean). The final proof should use the compiled arrays directly. Byte equality with the old implementation is unnecessary.

Write helper contracts against the relevant function lookups in any enclosing table. Prove that linking a shared module into either image preserves those lookups. A caller uses the helper's contract at an ordinary call site. Unfolding the callee's entire derivation in every caller would defeat modular proofs.

### Source size and readability

- Keep common definitions in one place. For example, link `Wide`, `Distance` and `Paint` into both images. Keep random sampling and construction reachable only from Build.
- Count nonblank, noncomment physical lines of the handwritten DSL, from each function header through its closing brace. Include helper bodies, named data declarations and the oracle declaration. Count a code line with a trailing comment once. Exclude Lean imports, enclosing quotations, proofs, compiler code and generated output.
- Use a consistent format with one statement per line. Report source lines per function and module, the shared subtotal, Build-only subtotal, Query-only subtotal and their sum. Give both entry totals separately. Track changes from the preceding milestone and review large or repeated functions. Establish the first complete baseline at M17.
- Limit code generation to language mechanics such as resolving names and assigning slots. Never hide an algorithm in a Lean macro, an assembly primitive or a lookup table to lower the count.

### Resource proof strategy

Use [`Shape.budget`](NormANN/Arena.lean) as the first target. Write `u = digits d k`, `W = 2^u`, `F = copies n k`, `H = height n`, `K = retained n d k` and `T = F H W^128`.

| Resource | Build | Query |
|---|---|---|
| Executed instructions, including norm requests and halt | ≤ `n T` | ≤ `T` |
| Ordinary memory including frames | ≤ `K + 18n + d + W^32` | ≤ `K + 5d + W^32` |
| Random address range | `randomWords n d k` | zero |
| Returned word | `K` | one-based ID or zero |

Use the [compiler cost recurrence](vendor/RamLang/Compiler/Resources.lean). A successful ordinary call charges argument setup, ten further instructions and the callee body including return. A function frame has two saved words plus every parameter, local and expression temporary. Add sequential work, take the maximum simultaneous stack use across sequential calls, and add a child's frame and peak to its live callers. Bound actual loop iterations, tests, failures and early exits. Charge the wrappers separately. The oracle count in `Exec` counts only marked requests. Ordinary function calls contribute instruction work.

Keep the ANN call graph acyclic by expressing its variable-length traversals as loops. This makes the maximum frame path a fixed constant for each image. The queued tree jobs remain data in future records, separate from the compiler stack. Wide operations touch a fixed five words. Array arguments are pointers. Passing a vector must never silently copy `d` words.

The proof should bound one numerical evaluation by a polynomial in `d,k`, one node on `s` IDs by `O((s+1) poly(d,k))`, one tree by `O(n H poly(d,k))` and one lookup by `O(H poly(d,k))`. Charge startup as well. For the final exponent, use [`Shape.rounds_bound` and `Shape.work_bound`](NormANN/Growth.lean). They absorb the height factor by bounding `F H` by `repeatUnits(n,k)² W`, then using `2/k ≤ ε`. This avoids leaving an extra log factor in the Query theorem.

Use [Width](NormANN/Width.lean) and [BitSpace](NormANN/BitSpace.lean) to finish. If an explicit internal ceiling needs adjustment, give a replacement budget and reprove its fit, growth and bit bounds before switching. Preserve the public exponents in `n` and the uniformity in `w,B`. Static code size still matters for representable code addresses and the chosen width.

## Milestones

### M00 · Establish the baseline

- [x] Run `./lean/check.sh` and `./lean/extract.sh --check` from the repository root. The audit covered 179 modules. Both exported arrays matched the current Lean definitions.
- [x] Check the pinned upstream source against the existing vendored core. In a temporary build, the ten additional modules listed in M01 compiled with warnings as errors and passed the local axiom policy.
- [x] Compile the following example with the general stack backend. The resulting layout had a seven-word entry frame and a fourteen-word helper frame. The entry wrapper called `main`. Both source calls inside `main` targeted the same `carry` body.
- [x] Execute the linked code on 16-bit words with inputs `(65535, 5, 16)`, stack base 1000 and dirty memory. A 21-word reservation returned 5 with status 1. A 20-word reservation halted with exhaustion status 2.

```lean
import RamLang.DSL.Elaborate
import RamLang.Logic.Contract
open RamLang

def exampleProgram : RamLang.Program := ram_program main {
  fn main(x, y, width) {
    let z = carry(x, y, width);
    return carry(z, y, width);
  }
  fn carry(x, y, width) {
    let k = width >> 1;
    let bias = ((0 - 1) >> 1) + 1;
    return ((x + bias) >> k) - (bias >> k) + y;
  }
}

#eval (Compiler.compile exampleProgram).map Compiler.CompiledProgram.report
```

M00 is a feasibility check. M01–M03 put a reproducible version and its proof under this repository's audit.

### M01 · Bring in the C-like frontend

Use the same `verifiable_algorithms` revision as the current vendor tree, `8001c323227c344c9e50ccb0419eb6da2b1f4ff5`. Copy the following source modules under `vendor/RamLang/` once. Record provenance and any edits. Retain the existing stack compiler and the local warning fixes.

| Directory | Additional Lean modules |
|---|---|
| `DSL/` | `Syntax`, `Elaborate`, `Automation`, `Derive` |
| `Logic/` | `Loop`, `EarlyReturn`, `Reprogram` |
| `Compiler/` | `Metadata`, `ExternalEntry`, `EntryRegisters` |

Import the specific modules through [`NormANN.lean`](NormANN.lean). The upstream umbrella also imports unrelated examples and the alternative backend. Keep the existing `lakefile.toml` vendor roots. Include the M00 example in `Source/Tests/`.

**Exit test.** The example elaborates and `Compiler.compile exampleProgram = .ok compiled` is proved. Check rejection of an uninitialized local, duplicate declaration, bad arity and missing return. Build with the sibling checkout absent from the search path.

**Completed.** All ten sources above are vendored unchanged at the recorded revision. [Frontend.lean](NormANN/Source/Tests/Frontend.lean) proves `Frontend.compiles` and `Frontend.frames`, checks both executions and checks the four diagnostics during the ordinary build. The example uses the standard stack compiler. The algorithm line count starts at M02. No resource constants changed.

### M02 · Share functions and count the source

1. Add a small module layer over `ram_program`. Resolve names in a common prefix of functions and append each entry's private functions. Gather signatures before elaborating bodies. Reject duplicate names and unresolved calls. Give Build and Query independent entry IDs.
2. Prove shared lookup stability for parameters, slots, bodies and callee IDs. Have the checker inspect the final linked table. Preserve source spans for reporting.
3. Add `lean/source-report.sh`. Read the same DSL definitions used by compilation, produce a readable listing and the line report above. Test blank lines, comments, nested blocks and a shared helper included by both entries.

**Exit test.** Two small programs use one handwritten helper and different entry functions. Both compile. The report counts the helper once in the combined total. A bad cross-module reference fails with its source name.

**Completed.** [Modules](NormANN/Source/Compiler/Modules.lean) defines `ram_module`, `Bundle.lookup_extend` and checked entry selection via `Bundle.link`. [Tests](NormANN/Source/Tests/Modules.lean) cover sharing, line counts and invalid modules. The [report](source-report.sh) counts the first five shared algorithm lines in [Wide](NormANN/Source/Algorithm/Wide.lean), with zero private lines. The test entry functions are excluded. No resource constants changed.

### M03 · Verify ordinary stack calls and the carry example

1. Reuse [`Compiler.lower`](vendor/RamLang/Compiler/Lower.lean) and [`Compiler.layouts`](vendor/RamLang/Compiler/Link.lean). Prove that every source call site has the ordinary capacity check, argument copies, frame setup, `call` to the unique linked entry and result spill. Prove saved frame/link restoration and `jumpReg` return. Check call sites structurally, since a raw count of `call` opcodes cannot identify their targets.
2. Compute the maximum sum of frame sizes along a reachable call path, including the entry and temporary slots. Prove the bound by a checked topological order. Repeated calls in a loop reuse the same capacity. Reject cycles in the ANN bundle with a diagnostic.
3. Prove the M00 source contract against `Wide.carry` using [Shift](NormANN/Shift.lean). For `k = floor(w/2)` and `S = 2^(w-1)`, show that logical shift of the wrapped `x+S` followed by subtraction of `S >> k` gives the signed shift. Cover odd and even widths. Apply [`Contract.compiled`](vendor/RamLang/Logic/Contract.lean) to the actual stack program.

**Exit test.** The two-call example returns the correct composed result with a live caller local, dirty memory and exactly 21 available stack words. Check an insufficient reservation reaches the distinct exhaustion path. Add nested calls, a tail-position call, a discarded result and an assignment overwriting an argument. Prove the call-site property for all of them.

**Completed.** [Stack](NormANN/Source/Compiler/Stack.lean) checks a fixed point of the frame-size recurrence. `Stack.decreases` proves it gives a topological order and `Stack.sufficient` proves the peak and absence of exhaustion. [CallSites](NormANN/Source/Compiler/CallSites.lean) proves `compiled_sites` and `distinct_bodies`. [Carry.contract](NormANN/Source/Proof/Carry.lean) transfers through two calls to [Frontend.machine](NormANN/Source/Tests/Carry.lean) in at most 202 instructions, with 21 live stack words. `Frontend.short_stack` proves the 20-word exhaustion path. [Call tests](NormANN/Source/Tests/Calls.lean) include the cyclic-graph rejection. The algorithm remains at five shared lines and zero private lines. Public resource constants are unchanged.

### M04 · Give the source a norm operation and resource contracts

- Declare one external function `norm(buffer)` of arity one. Resolve it by a checked declaration and ID. All occurrences elaborate to the ordinary call form. Reserve the only machine-specific body for this declaration.
- Add an oracle-aware source evaluation and contract layer over RamLang statements. Thread the fixed oracle and random image through every call. Record ordinary accesses and the ordered norm events with buffer addresses, signed arguments and replies. Define a projection to the existing ordinary access trace.
- State the source preconditions for a request. Its entire `d`-word buffer must be inside application memory, separated from the active stack, in the precision box, and the signed reply must fit. Express these facts so they imply [`PortOK`](NormANN/Spec.lean) on the corresponding machine state.
- Lift the primitive, sequencing, branch, loop, early-return and call rules, including cost and peak bounds. Prove compatibility with ordinary RamLang evaluation for routines that issue no requests. Adapt proof automation to reuse callee contracts.

**Exit test.** Prove a caller fills a buffer, calls `norm` twice with an intervening change, and receives the correct two replies in order. The proof records two requests and preserves a caller local. Show that an out-of-bounds or stack-overlapping buffer cannot satisfy the rule.

**Completed.** The [external declaration](NormANN/Source/Algorithm/Oracle.lean) adds one shared line, bringing the total to six shared and zero private lines. [Port.link](NormANN/Source/Compiler/External.lean) checks the function table and rejects recursive graphs. An external signature alone cannot pass the ordinary compiler. [Valid.portOK](NormANN/Source/Compiler/Request.lean) proves the physical buffer condition. [Eval.ofPlain and Eval.toPlain](NormANN/Source/Compiler/PortEval.lean) connect ordinary and oracle-aware evaluations. [Contracts](NormANN/Source/Compiler/PortContract.lean) and [call automation](NormANN/Source/Compiler/PortSteps.lean) account for time, stack and ordered effects. [Oracle.example_contract](NormANN/Source/Tests/Oracle.lean) checks two writes, two replies and a further stack call. The source bound of 114 body instructions reserves 12 for each external body. M05 must justify that cost in the linked machine. Public resource constants are unchanged.

### M05 · Compile the norm function and prove transfer

1. Extend the layout pass for the one external body. Use normal parameters, prologue, link, frame and epilogue. Emit one marked `.halt` inside the body and derive its absolute PC from the final layout. All sites call that body. Keep success and exhaustion halts unmarked.
2. [RamLang's ABI](vendor/RamLang/CallingConvention.lean) uses `r0` for the stack pointer. Inside the external body, save it in a reserved temporary such as `r10`, load the buffer pointer into `r0`, perform the marked request, move the reply to `r4`, restore `r0` and return normally. Prove the temporary survives the port. While `r0` holds the argument or reply, track the saved logical stack pointer and prohibit stack traffic or nested calls in that interval.
3. Extend the fragment simulation to [`NormANN.tick`](NormANN/Spec.lean). Reuse ordinary compiler lemmas on unmarked steps and prove the marked step separately. Establish trace agreement outside stack traffic, stack safety at every prefix, memory permissions, return state, work and request counts. Include capacity failure. The existing plain `WordRam.step` transfer alone would stop at the marked halt.
4. Expose a theorem analogous to `Contract.compiled` for port-aware programs. Check both normal and exhaustion exits. Derive `Runs` for successful invocations from the exact charged run, including the final halt.

**Exit test.** Transfer the M04 example to an actual linked array. Verify the norm pointer, negative reply, restored stack, one shared marked PC, two dynamic requests and an ordinary final halt. Include a caller that makes another ordinary call after the oracle. Reject swapped port and halt metadata.

**Completed.** [Program.linked](NormANN/Source/Compiler/PortLink.lean) proves the location of every ordinary body and the unique norm port. [stub_returns](NormANN/Source/Compiler/PortStub.lean) verifies all 12 instructions. [simulation](NormANN/Source/Compiler/PortSimulation.lean) and [Contract.compiled](NormANN/Source/Compiler/PortTransfer.lean) track every stack prefix, ordered requests, memory permissions and charged termination. [Oracle.machine](NormANN/Source/Tests/PortMachine.lean) proves the two replies and final result for arbitrary dirty memory. Concrete replays take 134 instructions with 16 stack words and 84 with 15, exhausting on the subsequent ordinary call. The swapped port fails the linkage predicate. Source counts remain six shared lines and zero private lines. No public resource constants changed.

### M06 · Move parameter setup into the algorithm

Implement the shared sizing helpers and parameter initialization in the DSL. Cover ceiling logs, powers, division for the copy count, levels, digits, height, trial cap, sample size, tree size, retained length and radius. Use [Generator](NormANN/Generator.lean) for equations and range facts. Keep parameter arithmetic visible in the source.

**Exit test.** Prove `retained_size(ctx) = K` and the initialized parameter record agrees with the mathematical definitions. Bound startup work by `O(1 + ceil(log₂ n) + d k)` including function traffic. Test `n = d = 1`, powers of two and adjacent sizes. No loop may run once per word bit when `w` can be arbitrarily large.

**Completed.** [Sizing](NormANN/Source/Algorithm/Sizing.lean) adds 46 shared lines, for 52 shared lines and zero private lines. [Counters](NormANN/Source/Proof/Counters.lean) proves exact instruction counts for the three helpers. [Sizing.contract](NormANN/Source/Proof/Sizing.lean) proves the returned length, all nine writes and work at most `1024 (ceil(log₂ n) + d k + 1)` inside the entry. [Context](NormANN/Source/Proof/Context.lean) proves the initialized record, framing and permissions. [Parameters.machine](NormANN/Source/Tests/Sizing.lean) includes the wrapper, costing 14 more instructions with 65 stack words. Replays check all 14 slots for unit inputs and at powers of two and their neighbors. Public resource constants are unchanged.

### M07 · Bootstrap a stack from the public machine interface

Keep [`Shape.start`](NormANN/Spec.lean). The six incoming words are `n,d,k,B,w,kept` in `r0..r5`. The result must be in `r0`. Use `Compiler.ExternalEntry` to install a verified adapter. Pass a context pointer to the source entry so the four-argument entry limit is respected. Never require an initialized stack or an extra input parameter from the caller.

- **Build.** The retained length is initially unknown. Save the six inputs in ordinary memory immediately after the `4dn` input words. Reserve a temporary stack immediately after this context. Call the M06 sizing function through that stack, receive `K`, release the entire frame chain, and copy the input context to its permanent scratch location before allowing record writes. Prove the temporary region fits the Build allowance and leaves the input intact. Any future records sharing those addresses can be written only after the temporary stack has been released.
- **Query.** Use the supplied `K`. Preserve `[0,K)` and the loaded query at `[K,K+4d)` during startup. No sizing pass over the retained data is allowed.
- **Both.** Starting at `K+18n` for Build or `K+4d` for Query, separate the three `d`-word vectors, the `d`-word norm buffer, the context, fixed wide scratch and the permanent stack. Prove disjointness and bounds using [Arena](NormANN/Arena.lean). Show that the live reservations fit even at minimum legal parameters. Prove representability of all addresses, frame sizes, links and code locations. After the source entry returns, move its result to `r0` and halt.

**Exit test.** Run a small stack-based entry under both public initial states with arbitrary dirty scratch. Prove input preservation, exact capacity sufficiency, return register and charged adapter costs. Parameterize this proof by the compiled frame bounds so M13 and M17 can instantiate it.

**Completed.** [Adapter.machine](NormANN/Source/Proof/Public.lean) certifies the six-register public entry and return to `r0`. [Bootstrap](NormANN/Source/Proof/Bootstrap.lean) proves input preservation and relocates all 14 Build context words after the 65-word sizing stack is released. [Layout](NormANN/Source/Proof/Layout.lean) places four vectors, the context, 242 scratch words and up to 65536 stack words inside the same budget. [Launch](NormANN/Source/Compiler/Launch.lean) charges the complete checked invocation and prologue at arbitrary adapter PCs. Total adapter allowances are `111 + Sizing.work s` for Build and 33 for Query, including the final halt. [Adapter.probe](NormANN/Source/Tests/Adapter.lean) proves both public starts with five permanent stack words and replays both one-word-short failures. Algorithm lines remain 52 shared and zero private. No public resource constants changed.

### M08 · Implement wide operations through stack helpers

Use five consecutive words for a wide value and a pointer for each input or output. Allocate named, fixed scratch slices in application memory. Pass them explicitly to the helper that needs them. A function returns a scalar result or writes a caller-supplied output slice. Specify which operands can alias. This fits the existing single-word return convention and keeps the first version of the language small.

1. Prove decode, copy, negate, addition, subtraction and scaling against [WideInput](NormANN/WideInput.lean) and [Range](NormANN/Range.lean). Factor repeated five-word operations into small loops.
2. Use `carry` for sign, absolute value, comparison and maximum. Evaluate a sign once per decision. Reuse the fixed-width representation lemmas from [WideWord](NormANN/WideWord.lean).
3. Implement signed floor division by bisection against [Quotient](NormANN/Quotient.lean). Prepare invariant operands once per coordinate. Call the comparison helper through the stack in every round.

**Exit test.** Prove exact results and framing for every supported input, including odd widths, `B = w`, the endpoint `2^(2w)`, ties and negative nonintegral quotients. Prove `32u + 2` bisection rounds with a fixed simultaneous stack bound. Check permitted in-place cases and disjoint output cases.

**Completed.** [Arithmetic](NormANN/Source/Algorithm/Arithmetic.lean) adds 74 shared lines for 126 shared and zero private. [Slices](NormANN/Source/Proof/Slices.lean) proves framing and the in-place rule. [Linear](NormANN/Source/Proof/Linear.lean), [Decode](NormANN/Source/Proof/Decode.lean), [Compare](NormANN/Source/Proof/Compare.lean) and [Select](NormANN/Source/Proof/Select.lean) prove the fixed-width results. [floor_run](NormANN/Source/Proof/Division.lean) proves signed floor division in `32u+2` rounds and at most `100+725 (32u+2)` body instructions. Division needs 45 simultaneous stack words and input decoding needs 46. [Replays](NormANN/Source/Tests/Arithmetic.lean) cover in-place and disjoint operands, odd and even widths, signed endpoints, full-width precision, ties and negative fractions. Public resource constants are unchanged.

### M09 · Verify the first complete numerical operation

Implement `scan`, `fill_grid`, `measure`, `check` and `normalize`. In each scan iteration, compute a coordinate difference once, take its absolute value, then conditionally update the maximum. Write exactly `d` grid words and use the shared stack function `norm`. Share the preparation between distance and normalization.

**Exit test.** Prove agreement with [`Wide.test` and `Wide.normal`](NormANN/WordDistance.lean) and the grid validity lemmas. Each invocation of `check` or `normalize` uses one norm request and `O(d (u+1))` executed work. Check identical points, negative coordinates, equality at the threshold and both multipliers 3 and 5. Produce a compiled distance example with an admissible oracle and a dirty scratch area.

**Completed.** [Distance](NormANN/Source/Algorithm/Distance.lean) adds 53 shared lines, bringing the total to 179 with no private lines. [scan_run](NormANN/Source/Proof/Scan.lean) folds the coordinate maxima. [fill_run](NormANN/Source/Proof/Fill.lean) constructs the complete signed buffer. [check_correct and normalize_correct](NormANN/Source/Proof/Distance.lean) use the grid validity theorem, preserve live RAM and prove exactly one request and at most `36000*d*(u+1)` instructions per body. The linked stack peaks are 119 and 117 words. [Replay tests](NormANN/Source/Tests/Distance.lean) exercise equality, signs, both multipliers and dirty RAM with a proved accurate oracle. The public budgets are unchanged.

### M10 · Verify the objective and stencil

Implement the objective buffer, squared terms and reply conversion. Use one `evaluate_at` function for the center and both neighbors. Pass the perturbation axis and offset explicitly. Compute the center once and keep the forward slope needed on acceptance. Avoid a separate vector copy per neighboring evaluation.

**Exit test.** Match [WordObjective](NormANN/WordObjective.lean), [WordTrial](NormANN/WordTrial.lean) and [Schedule](NormANN/Schedule.lean). Prove each actual buffer is valid. One objective uses one norm request. An attempt uses at most `1 + 2d`. Test acceptance, rejection and both boundary directions, including the first and last axes.

**Completed.** [Objective](NormANN/Source/Algorithm/Objective.lean) adds 70 shared lines for a total of 249, with no private lines. [eval_run](NormANN/Source/Proof/Evaluate.lean) evaluates one perturbed objective with a single grid pass and one valid request. [valid_stencil](NormANN/Source/Proof/Gaps.lean) derives all buffer obligations from the box invariant. [attempt_correct](NormANN/Source/Proof/Attempt.lean) agrees with the cached schedule, word attempt and integer step, charging `1 + 2*d` requests and at most 145 stack words including the attempt frame. [Two-axis tests](NormANN/Source/Tests/Objective.lean) cover acceptance, rejection, stored high bits and forward and backward perturbations. Public budgets are unchanged.

### M11 · Compose the numerical solver and cut

Complete these steps in order, retaining a separate proof for each loop.

- [x] Retry until the first success or `20u` attempts. Show that the next iteration uses its assigned draw block even after early success.
- [x] Initialize the vectors, accumulate iterates, project updates and enforce the box invariant. Prove the iteration bound and abort behavior against [WordRun](NormANN/WordRun.lean).
- [x] Iterate over scales, implement midpoint rounding and parity, and return the fallback result when required. Use [WordColor](NormANN/WordColor.lean) and `Sched.batch_eq`. Read seeds from ordinary memory so the same procedure works during Query.
- [x] Derive a polynomial bound for one call to `paint` from the source contracts. Include work for vector updates, branches, calls and loads even on unsuccessful paths.

**Exit test.** Prove equality to `Setup.paint` for every stored seed, including tie and abort cases. Bound norm requests by `1 + (2d+1) · levels(d) · iterations · retries` using the actual tuning definitions. Establish that all numerical routines use zero random reads and preserve the index and their live inputs.

**Completed.** [Solver](NormANN/Source/Algorithm/Solver.lean) adds 118 shared lines, for 367 combined. [retry_run](NormANN/Source/Proof/Retry.lean), [advance_run](NormANN/Source/Proof/Advance.lean) and [solve_run](NormANN/Source/Proof/Solve.lean) cover the actual stored draws, projection, accumulated iterates and abort. [scales_run](NormANN/Source/Proof/Scales.lean) tracks both parities and the successful scales. [paint_run](NormANN/Source/Proof/Paint.lean) returns exactly the setup bit for every sample. [paint_stored, check_stored and numerical_time](NormANN/Source/Proof/Numerical.lean) enforce zero random access and bound work by `base d k ^ 21` and requests by `1+(2*d+1)*levels d*((2^u)^14)*(20*u)`. [Replays](NormANN/Source/Tests/Solver.lean) use reduced parameters, test ties, abort and early acceptance and check the 204-word peak. The public budgets are unchanged.

### M12 · Verify one path through a placed tree

Use the fixed-stride [`Placed` and `Indexed`](NormANN/Placed.lean) representation used by the current machine proofs. Factor its representation and frame lemmas into a shared module if needed, keeping their statements available to the old implementation. Use `Codec.raw` to view ordinary RAM. Preserve the absolute right pointer, adjacent left child, stored sample and unspecified spare bits.

Implement one iterative path function. Prove its invariant against [`Setup.search`](NormANN/Tree.lean) with remaining tree depth as a decreasing measure. Distance and cut evaluation use the shared M09 and M11 routines.

**Exit test.** Cover failure, singleton hit and miss, accepted and rejected center, and each cut direction. Prove that no absent child is read. A path follows at most one child per node. Reads stay within their regions and writes stay outside the retained prefix.

**Completed.** [Path](NormANN/Source/Algorithm/Path.lean) adds 28 Query-only lines. Totals are 367 shared, 367 Build, 395 Query and 395 combined. [Records](NormANN/Source/Proof/Records.lean) preserves the existing `Asm.Placed` and `Asm.Indexed` relations on `Codec.raw`. [path_run](NormANN/Source/Proof/Path.lean) follows one child, returns `Setup.search` encoded as zero or ID plus one and charges at most one numerical call per visited record. Its stack peak is 224 words regardless of depth. [Tests](NormANN/Source/Tests/Path.lean) cover all seven branch outcomes, with adjacent and absolute children returning different IDs. Public budgets are unchanged.

### M13 · Certify Query independently of Build

Implement the forest loop and return on the first hit. Charge the complete traversal when every tree fails. Link the common functions and Query with the M07 adapter. Prove `Source.query_machine` with the input and output guarantees of [`Asm.query_machine`](NormANN/QueryCode.lean).

**Exit test.** For any correctly placed index of the required depth, any valid query, arbitrary scratch and any random image, the compiled program returns the ID specified by `Setup.query` or zero. Prove no random reads, protection of every word below `K`, and a work bound of startup plus `F` times the path bound. Test the last possible hit and all misses. As an integration check, compose **old Build with new Query** using the shared representation.

**Completed.** [Query](NormANN/Source/Algorithm/Query.lean) adds 17 lines (367 shared, 45 Query-only, 412 combined). `Query.lookup_run`, `Query.entry_run`, `Source.query_machine` and `Tests.old_build_new_query` certify the first-hit forest, the linked program and composition through any relocated scratch. Machine tests cover the last hit and all misses. The checked stack maximum is 244 words. The public budgets are unchanged.

### M14 · Verify stable filtering and candidate selection

Implement one stable filtering loop for the center remainder and both cut sides. Reuse `check` with multiplier 3 and `paint`. Keep the two child intervals consecutive in the destination ID buffer. Use [Rows](NormANN/Rows.lean), [Decide](NormANN/Decide.lean) and [Rule](NormANN/Rule.lean) for the list and predicate specifications.

**Exit test.** Prove agreement with `Setup.test`, including center priority and exact counts at the half and `4095/4096` thresholds. Prove nonoverflow of the integer comparisons. Cover duplicate input coordinates, empty child lists, rejection and preservation of the original ordered IDs. Charge up to three linear scans.

**Completed.** [Filter](NormANN/Source/Algorithm/Filter.lean) adds 44 Build lines (411 Build, 412 Query, 456 combined). `Build.collect_loop`, `Build.balanced_run` and `Build.choose_run` establish stable lists, adjacent child ranges, exact integer thresholds, center priority and preservation of the source across all three passes. `choose` uses at most 248 stack words including its own frame. Tests cover coincident coordinates, empty output, equality and rejection. Public budgets are unchanged.

### M15 · Verify random draws and the capped node loop

Implement the local mask, selector decoding, sample copy, candidate test and bounded retry loop. Use [Random](NormANN/Random.lean) for the exact addresses. Preserve the original coupling of one center and cut anchor per attempt, depth-shared blocks, and separate tree blocks. Account for reserved but unread draws after early exit.

**Exit test.** For every fixed random image, match `Setup.node` exactly. Prove the random-address bound and the write regions on both success and rejection. Cover an out-of-range selector, success on the first and last attempt, and full exhaustion. The Build result on exhaustion is an algorithmic failure record. Stack exhaustion must be impossible on admissible inputs.

**Completed.** [Sampling](NormANN/Source/Algorithm/Sample.lean) adds 33 Build lines (444 Build, 412 Query, 489 combined). `Build.copy_run`, `Build.draw_run` and `Build.sample_run` use `BlockAt` for the entire reservation and prove the exact first successful rule or failure for every image. A valid draw uses the same anchor for both tests. The stack maximum through `sample_node` is 287 words. Replays check the actual random addresses for invalid selectors, rejection, first and last hits, and exhaustion. Public budgets are unchanged.

### M16 · Verify one tree and its pending jobs

- [ ] Port terminal record writes, fork headers, child addresses and the five-word pending-job format from [Job](NormANN/Job.lean) and [Zone](NormANN/Zone.lean).
- [ ] Alternate the two ID buffers. Prove a left subtree preserves the queued right job and its IDs, and a right subtree preserves the completed left subtree. Both children advance to the same next-depth random block.
- [ ] Implement a single depth-first work loop over the pending records. Reuse the induction behind [GrowCode](NormANN/GrowCode.lean). Prove completion at the incoming continuation and establish `Placed` for `Setup.grow`.

**Exit test.** Include empty jobs, singleton, failed candidate selection, center, cut and nested sibling cases. Prove the reservation of `max(1,4s−1)` records for a job of size `s`. Use the disjoint child lists to bound work by a polynomial in `d,k` times `((3t+1)s+1)` at remaining height `t`. No call chain grows with tree depth.

**Completed.** [Tree](NormANN/Source/Algorithm/Tree.lean) adds 55 Build lines (499 Build, 412 Query, 544 combined). `Build.fork_run`, `Build.combine` and `Build.grow_run` verify five-word jobs, the alternating buffers, sibling preservation, the shared next-depth cursor and `Placed` on return to the incoming continuation. The existing `quota` and `cap_children` bound the reservation. `grow_price` charges the two disjoint children, and the whole loop needs 308 stack words independently of depth. Replays include empty, singleton, exhausted, nested center and selected cut jobs. Public budgets are unchanged.

### M17 · Certify Build and assemble the complete source pair

Initialize IDs, enqueue each root, call the tree routine and advance the forest cursor. Link the actual Build image. Use the random-image equations of [BuildForest](NormANN/BuildForest.lean) and the resource argument of [BuildCost](NormANN/BuildCost.lean).

**Exit test.** Prove `Source.build_machine` against the [existing machine specification](NormANN/BuildCode.lean) for every allowed input and random image. Preserve input data and completed trees. Show the exact `Indexed` relation for `Setup.build`, the returned length `K` and the charged work and space bounds. Compose new Build with old Query and then both new programs after arbitrary replacement of memory outside the retained prefix, subject to loading the query. Publish the first complete line report and review duplicate source.

**Completed.** [Build](NormANN/Source/Algorithm/Build.lean) adds 27 lines. The [line report and review](source-lines.md) records 367 shared, 159 Build-only and 45 Query-only lines (526 Build, 412 Query, 571 combined). `Build.tree_run`, `Build.entry_run`, `Build.build_time` and `Source.build_machine` establish `Indexed` for the fixed random image, returned `K`, 345 stack words and unchanged public bounds. [Mixed](NormANN/Source/Tests/Mixed.lean) checks both combinations and the compiled pair. The [singleton replay](NormANN/Source/Tests/Pair.lean) uses full tuning and replaces all nonretained memory before Query.

### M18 · Recover the public theorems for the compiled pair

1. Assemble a single bound for each entry, including any temporary stack, persistent scratch, adapters, saved words, argument evaluation, every call and final halt. Bound random addresses by their maximum reserved extent. Prove every reachable call has capacity and every signed result and address fits.
2. Prove `Source.machines` by following [Finish](NormANN/Finish.lean). Compose the two machine theorems through the retained representation. Apply `Setup.Valid.answers_ram` to the same pointwise answer for each random image. Preserve the same accurate oracle across both phases.
3. Prove `Source.verified : NormANN.Target` with the new programs as explicit witnesses. Prove `Source.standard_width` and the combined bit-space result with the new code and frame constants. Include a theorem mentioning the concrete pair so a proof for the legacy witnesses cannot satisfy this gate.

**Exit test.** The unchanged public definitions of `Fits`, `Implements`, `Bounds` and `Target` all apply. For `k = ⌈2/ε⌉`, the new proofs establish all of the following.

- Build time, peak words and random extent at most `n^(1+ε) (2dk)^C`. Query time at most `n^ε (2dk)^C` and Query memory at most `K + (2dk)^C`.
- Approximation `O(ε⁻² log(2d))`, soundness for every returned ID, and success probability at least `99/100` for each fixed promised query. This is a worst-case execution bound with a probability guarantee for the answer.
- Uniform programs, `O(log(2dk))` oracle precision and sufficient width `w ≥ max(B, C ceil(log₂(2ndk)))` for a fixed constant. No runtime dependence on an unbounded `B` or `w`. The chosen-width theorem also accounts for the combined memory in bits.

**Completed.** [Correctness](NormANN/Source/Correctness.lean) proves `Source.machines`, the explicit `Source.uniform` statement with `C = 2^55`, `Source.verified` and `Source.standard_width`. The shared width and bit-cost lemmas charge both RAM images and randomness, with the actual linked code sizes in the chosen width. The executable axiom gate now includes both linked programs. No algorithm changes (571 distinct lines) and no increase to the public budgets.

### M19 · Audit and export the source implementation

- Extend [Audit](Audit.lean) to check successful compilation, specific witnesses, unique function ranges, valid call targets and ordinary return sequences, checked stack bounds, port locations and unmarked terminal halts. Check that every declared source call has a matching stack-call site in the final image. Check adapter calls as well. Retain the existing whole-module and executable axiom restrictions.
- Preserve the old exact-size tests while they refer to the legacy arrays. For the new images, verify the layout against the compiler metadata and report lengths for diagnostics. The standard stack linker can place the successful halt before the function bodies. Replace the assumption that success is always the last array element.
- Teach [extract.sh](extract.sh) to use linked function and port metadata. Its instruction printer already supports `call` and `jmpr`. Replace the hard-coded order of inlined loop comments for the new images. Mark functions and ports without changing PC-to-line correspondence. During migration compare both pairs under distinct output names.
- Run the line report, diagnostics, source contract fixtures and small linked examples from `check.sh`. Add a byte comparison for the selected assembly exports. Exercise stale output, a missing function, a redirected call, a missing port and insufficient stack as negative cases. Keep full-scale solver verification symbolic because even minimum tuning can require enormous runs.

**Exit test.** A clean run checks all new and old modules. A changed call target or port fails a check even when the array has the same length. Reformatting source changes the report only as intended. The published assembly can be regenerated deterministically.

**Completed.** [Inspection](NormANN/Source/Proof/Inspection.lean) proves `linked_sites` for the public images and checks every source body, stack call and spill, return, range, norm mark and adapter. [Negative tests](NormANN/Source/Tests/Inspection.lean) mutate both images. A stale listing was also rejected at byte one and restored. The audit checks the proof witnesses and both executable definitions. [Assembly](NormANN/Source/Assembly.lean) prints metadata at exact PCs. At M19 the migration export compared both pairs. M20 separates the legacy exporter. The new images have 6,340 and 5,015 instructions, 112 and 94 calls including the adapters, and one norm site each at PC 76. Source remains 571 lines with the same budgets.

### M20 · Switch the public entry points

- Make `NormANN.verified`, `Shape.machines` and `Shape.standard_width` refer to the source-compiled pair. Keep existing theorem names and guarantees. Update the imports and expose the legacy implementation separately for comparison. Keep one canonical Build and Query pair in the documentation, audit and exported files.
- Regenerate `Build.asm` and `Query.asm`. Update [README](README.md), [program definitions](program-definitions.md), [theorem statement](theorem-statement.md) and [mathematical statements](mathematical-statements.md). Link the C-like functions, their contracts, the resource report and the exact public theorems. Remove stale claims about the fixed local bank, absence of a stack and the old code lengths from descriptions of the new pair.
- Verify from a fresh copy containing only the intended repository files. Clear any custom Lean paths. Bootstrap from the pinned dependencies with no other project checkout accessible. Run all checks, regenerate the exports twice and require a clean diff. Keep the last passing legacy version available until this succeeds.

**Exit test.** A new reader can start from this repository alone, locate both source entry functions, inspect the shared helpers, reproduce the line report, build the proofs and regenerate the exact assembly certified by the public theorems.

**Completed.** [`NormANN.verified` and `Shape.machines`](NormANN/Finish.lean) and [`Shape.standard_width`](NormANN/BitSpace.lean) now use the compiled pair. The committed [Build.asm](Build.asm) and [Query.asm](Query.asm) are the canonical listings. The [legacy proof](NormANN/Legacy.lean) and [separate exporter](legacy-extract.sh) reproduce the earlier pair. The [line report](source-lines.md) is unchanged at 367 shared, 159 Build-only and 45 Query-only lines, 571 combined. The public time, memory and accuracy bounds hold with `C = 2^55`. The chosen-width coefficient is `16384 + 6340 + 5015 = 27739`.

A fresh filesystem with the pinned Lean toolchain, no custom `LEAN_PATH` and no access to another checkout fetched the locked dependencies and built the project. The [audit](Audit.lean) covered all 328 modules. Both regenerations of the listings matched the [digests](assembly.sha256) and left the checked files unchanged. The [reader's guide](README.md) links the [source and contracts](program-definitions.md), [theorem reference](theorem-statement.md) and [mathematical statements](mathematical-statements.md).

## Checks for every milestone

From the repository root, run the current checks after every completed milestone.

```sh
./lean/check.sh
./lean/extract.sh --check
git diff --check
```

From M02 onward also run `./lean/source-report.sh` and record the line-count change for the touched modules. Before merging a milestone, check the following.

- Every new Lean module is imported by `NormANN.lean` and audited. Warnings are errors. Leave no `sorry`, `admit`, new axioms, unverified compiler passes or bypasses for generated code.
- The project-wide permitted axioms remain `propext`, `Quot.sound` and `Classical.choice`. Executable program definitions must remain independent of `Classical.choice`. Check the new programs as soon as they exist.
- Each new function has a checked body, contract, work and stack bounds, and tests of its relevant edge cases. Each source call follows the stack convention. Any new compiler feature has a simulation lemma and a small execution fixture.
- Record the completed milestone, checked theorem names, changed source-line totals and any change to resource constants in this document. Keep the old proof passing until the public switch. No milestone depends on a future proof placeholder.
