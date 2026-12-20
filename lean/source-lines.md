# C-like source and stack usage

Run `./lean/source-report.sh` from the repository root for the per-function counts and starting lines. Add `--list` to read the functions in order. The report uses the declarations passed to the compiler. It counts nonblank, noncomment lines including braces and the external declaration, with shared definitions counted once.

| Code | Functions including the external | Lines |
| --- | ---: | ---: |
| Shared | 35 | 367 |
| Build only | 15 | 159 |
| Query only | 3 | 45 |
| Combined | 53 | 571 |

| Entry | Lines including shared code | Permanent stack reservation | Initial sizing stack |
| --- | ---: | ---: | ---: |
| [Build](NormANN/Source/Algorithm/Build.lean) | 526 | [345 words](NormANN/Source/Proof/BuildImage.lean) | 65 words |
| [Query](NormANN/Source/Algorithm/Query.lean) | 412 | [244 words](NormANN/Source/Proof/QueryImage.lean) | Uses the permanent stack |

The initial Build stack is released before the permanent stack is used. [The adapter](NormANN/Source/Proof/Layout.lean) reserves a 256-word context and four vectors beside the stack. Every invocation uses a frame. Tree depth determines the number of jobs processed by [grow](NormANN/Source/Algorithm/Tree.lean), independently of the call depth.

## Review of shared code

Both phases use the same [sizing](NormANN/Source/Algorithm/Sizing.lean), [distance](NormANN/Source/Algorithm/Distance.lean) and [paint](NormANN/Source/Algorithm/Solver.lean) implementations. The two longest shared routines, `retained_size` and `paint`, each occupy 27 lines. The latter calls one `marks` loop twice, for the computed and fallback values. A single [collect_ids](NormANN/Source/Algorithm/Filter.lean) loop handles all three stable passes. The two short count stores in `choose` keep the center return ahead of both cut passes. Both forks and roots use the same five-word `enqueue`. The longest function overall is the 28-line [search](NormANN/Source/Algorithm/Path.lean). Its single loop follows both center and cut nodes without recursion. The remaining copies of shared routines in the two assembly files let each program run independently.
