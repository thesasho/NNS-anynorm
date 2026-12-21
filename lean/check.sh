#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Keep the user's default toolchain and shell profile unchanged.
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/v4.2.4/elan-init.sh |
    sh -s -- -y --no-modify-path --default-toolchain none
fi
lake_cmd=(elan run --install "$(cat lean-toolchain)" lake)
"${lake_cmd[@]}" --version

# Fetch the cache for the Mathlib imports and their transitive dependencies.
find . -path ./.lake -prune -o -name '*.lean' -exec awk '
  $1 == "import" && $2 ~ /^Mathlib\./ { print $2 }
' {} + | sort -u | xargs "${lake_cmd[@]}" exe cache get

"${lake_cmd[@]}" --wfail build +NormANN.Source.BuildQuery
"${lake_cmd[@]}" env lean --stdin -DwarningAsError=true <<'LEAN'
import NormANN.Source.BuildQuery
import Lean.Util.CollectAxioms
import Lean.Util.Path

#print axioms NormANN.Source.Listing.correct
#print axioms NormANN.Source.standard_width

open Lean NormANN.Source.Listing in
run_cmd do
  let common := [``propext, ``Quot.sound]
  for name in [``compiledBuild, ``compiledQuery] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless common.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    logInfo m!"{name} uses {axioms}"

  -- Include unused declarations and vendored modules. Share the traversal of
  -- transitive dependencies, including Mathlib, across all declarations.
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    unless file.extension == some "lean" do continue
    let root := if file.components.contains "vendor" then "vendor" else "."
    let mod ← moduleNameOfFileName file (some root)
    let some idx := env.getModuleIdx? mod
      | throwError "{file} is outside the imports of NormANN.Source.BuildQuery"
    let names := env.header.moduleData[idx]!.constNames
    let (_, next) := ((names.forM CollectAxioms.collect).run env).run state
    state := next
    for ax in state.axioms do
      unless (``Classical.choice :: common).contains ax do
        throwError "{mod} depends on unexpected axiom {ax}"
    count := count + 1
  logInfo m!"Checked all declarations in {count} modules. Axioms used: {state.axioms}"
LEAN
