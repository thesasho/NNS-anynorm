import NormANN
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Run with `./check.sh`. The proof checks are independent of the two
    code generation tests below. -/

open NormANN NormANN.Asm

example : Target := verified
example : Target := Source.verified

#print axioms NormANN.Source.verified
#print axioms NormANN.Source.standard_width
#print axioms NormANN.Source.buildProgram
#print axioms NormANN.Source.queryProgram

#print axioms NormANN.verified
#print axioms NormANN.Shape.standard_width
#print axioms NormANN.Asm.buildProgram
#print axioms NormANN.Asm.queryProgram

open Lean in
run_cmd do
  -- Check the actual existential witnesses, independently of the public aliases.
  let some proof := (← getEnv).find? ``Source.verified | throwError "missing source theorem"
  let some body := proof.value? | throwError "missing witness proof"
  for name in [``Source.buildProgram, ``Source.queryProgram, ``Source.uniform] do
    unless body.getUsedConstants.contains name do
      throwError "Source.verified does not use {name}"
  let common := [``propext, ``Quot.sound]
  for name in [``buildProgram, ``queryProgram, ``Source.buildSource, ``Source.querySource,
      ``Source.buildProgram, ``Source.queryProgram,
      ``Source.Tests.Frontend.compiled, ``Source.Tests.Calls.image, ``Source.Tests.Oracle.program] do
    for ax in ← collectAxioms name do
      unless common.contains ax do
        throwError "{name} uses an unexpected axiom {ax}"

  -- Check every source, including helpers outside the main theorem's dependencies.
  -- Share the visited set so each transitive dependency is traversed only once.
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    unless file.extension == some "lean" do continue
    let root := if file.components.contains "vendor" then "vendor" else "."
    let mod ← moduleNameOfFileName file (some root)
    if mod == env.mainModule then continue
    let some idx := env.getModuleIdx? mod
      | throwError "{file} is missing from the imports of NormANN.lean"
    let names := env.header.moduleData[idx]!.constNames
    let (_, next) := ((names.forM CollectAxioms.collect).run env).run state
    state := next
    for ax in state.axioms do
      unless (``Classical.choice :: common).contains ax do
        throwError "{mod} uses an unexpected axiom {ax}"
    count := count + 1
  logInfo m!"Checked the axioms of all declarations in {count} project modules"

#eval Source.Inspection.build.check
#eval Source.Inspection.query.check

/-- Force assembly of the actual instruction array and check the final halt.
    The guard is a regression test for code generation, outside the proof. -/
def checkEntry (p : NormANN.Program) (expected : ℕ) : IO Unit := do
  unless p.code.size == expected && p.code[expected-1]? == some .halt &&
      !isPort p (expected-1) do
    throw <| IO.userError s!"Unexpected program layout, size {p.code.size}"
  IO.println s!"Assembled {p.code.size} instructions"

#eval checkEntry buildProgram 7441672
#eval checkEntry queryProgram 4913880
