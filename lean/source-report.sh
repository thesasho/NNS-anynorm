#!/usr/bin/env bash
# Report only the DSL bodies already migrated. Fixtures live in a separate bundle.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

case "${1:-}" in
  ""|--list) ;;
  *) echo "usage: $0 [--list]" >&2; exit 2 ;;
esac

lake --quiet build NormANN.Source.Programs
SHOW_SOURCE="${1:-}" lake env lean -DwarningAsError=true --stdin <<'LEAN'
import NormANN.Source.Programs
#eval show IO Unit from do
  NormANN.Source.sourceReport ((← IO.getEnv "SHOW_SOURCE") == some "--list")
LEAN
