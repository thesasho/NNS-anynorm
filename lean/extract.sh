#!/usr/bin/env bash
# Print the two public programs, one instruction per PC.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

case "${1:-}" in
  ""|--check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

lake --quiet --wfail build NormANN.Source.Assembly
out=$(mktemp -d .lake/assembly.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
ASSEMBLY_DIR="$out" lake env lean -DwarningAsError=true --stdin <<'LEAN'
import NormANN.Source.Assembly
open NormANN.Source
#eval show IO Unit from do
  let some out ← IO.getEnv "ASSEMBLY_DIR" | throw <| IO.userError "Missing output directory"
  Assembly.dump Inspection.build out "Build.asm"
  Assembly.dump Inspection.query out "Query.asm"
LEAN

if [[ ${1:-} == --check ]]; then
  # Verify the fresh bytes and both checked-in listings.
  (cd "$out" && sha256sum --check -) < assembly.sha256
  for file in Build.asm Query.asm; do
    cmp "$file" "$out/$file"
    echo "$file matches the Lean export."
  done
else
  for file in Build.asm Query.asm; do
    mv "$out/$file" "$file"
  done
fi
