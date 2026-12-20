import NormANN
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Run with `./check.sh`. The proof checks are independent of the two
    code generation tests below. -/

open NormANN

example : Target := verified
example : Target := Source.verified

#print axioms NormANN.Source.verified
#print axioms NormANN.Source.standard_width
#print axioms NormANN.Source.buildProgram
#print axioms NormANN.Source.queryProgram

#print axioms NormANN.verified
#print axioms NormANN.Shape.standard_width

open Lean in
run_cmd do
  -- Check the actual existential witnesses, independently of the public aliases.
  let some proof := (← getEnv).find? ``Source.verified | throwError "missing source theorem"
  let some body := proof.value? | throwError "missing witness proof"
  for name in [``Source.buildProgram, ``Source.queryProgram, ``Source.uniform] do
    unless body.getUsedConstants.contains name do
      throwError "Source.verified does not use {name}"
  for (publicName, sourceName) in [(``verified, ``Source.verified), (``Shape.machines, ``Source.machines),
      (``Shape.standard_width, ``Source.standard_width)] do
    let some decl := (← getEnv).find? publicName | throwError "missing {publicName}"
    unless decl.value?.any (fun e => e.getUsedConstants.contains sourceName) do
      throwError "{publicName} does not use {sourceName}"
  let common := [``propext, ``Quot.sound]
  for name in [``Asm.buildProgram, ``Asm.queryProgram, ``Source.buildSource, ``Source.querySource,
      ``Source.buildProgram, ``Source.queryProgram,
      ``Source.Listing.compiledBuild, ``Source.Listing.compiledQuery,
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
