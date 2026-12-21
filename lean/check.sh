#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --paranoid ) ]]; then
  echo "Usage: $0 [--paranoid]" >&2
  exit 2
fi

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
#print axioms NormANN.Source.verified

open Lean NormANN.Source.Listing in
run_cmd do
  let common := [``propext, ``Quot.sound]
  for name in [``compiledBuild, ``compiledQuery] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless common.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    logInfo m!"{name} uses {axioms}"

  -- Lean records transitive axioms for each imported declaration, including
  -- the ones outside the dependency closure of the three main theorems.
  let env ← getEnv
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    unless file.extension == some "lean" do continue
    let root := if file.components.contains "vendor" then "vendor" else "."
    let mod ← moduleNameOfFileName file (some root)
    let some idx := env.getModuleIdx? mod
      | throwError "{file} is outside the imports of NormANN.Source.BuildQuery"
    for name in env.header.moduleData[idx]!.constNames do
      for ax in ← collectAxioms name do
        unless (``Classical.choice :: common).contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
        used := used.insert ax
    count := count + 1
  logInfo m!"Checked all declarations in {count} modules. Axioms used: {used.toList}"
LEAN

if [[ ${1:-} == --paranoid ]]; then
  # Export the three theorems and their transitive dependencies from this build.
  proof=$(mktemp)
  trap 'rm -f "$proof"' EXIT
  export LEAN_ABORT_ON_PANIC=1
  "${lake_cmd[@]}" env leanexport NormANN.Source.BuildQuery -- \
    NormANN.Source.Listing.correct NormANN.Source.standard_width NormANN.Source.verified > "$proof"
  "${lake_cmd[@]}" check --paranoid --from-export "$proof"
fi
