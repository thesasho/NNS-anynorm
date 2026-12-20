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

"${lake_cmd[@]}" --wfail build
"${lake_cmd[@]}" env lean -DwarningAsError=true Audit.lean
./source-report.sh
./extract.sh --source-only --check
echo "NormANN build and audit passed."
