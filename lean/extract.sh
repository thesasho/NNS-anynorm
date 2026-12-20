#!/usr/bin/env bash
# Print the two public programs, one instruction per PC.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

if [[ ${1:-} == --source-only ]]; then
  shift
else
  ./legacy-extract.sh "$@"
fi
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
  Assembly.dump Inspection.build out "SourceBuild.asm"
  Assembly.dump Inspection.query out "SourceQuery.asm"
LEAN

if [[ ${1:-} == --check ]]; then
  # A clean checkout needs only the committed digests. Also catch stale local listings.
  (cd "$out" && sha256sum --check -) < source-assembly.sha256
  for file in SourceBuild.asm SourceQuery.asm; do
    if [[ -e $file ]]; then
      cmp "$file" "$out/$file"
      echo "$file matches the Lean export."
    fi
  done
else
  for file in SourceBuild.asm SourceQuery.asm; do
    mv "$out/$file" "$file"
  done
fi
