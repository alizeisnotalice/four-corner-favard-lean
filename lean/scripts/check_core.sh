#!/bin/sh
# A supplemental replay target omitting the large banks of concrete rows.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
set --
for name in $(awk '$1 == "import" { print $2 }' Checks/AnalyticCore.lean); do
  set -- "$@" "+$name:olean"
done
lake build "$@"
mkdir -p .lake/core/Checks
lake env lean -j1 -DElab.async=false -o .lake/core/Checks/AnalyticCore.olean Checks/AnalyticCore.lean
lake env sh -ec '
  export LEAN_PATH="$PWD/.lake/core:$LEAN_PATH"
  leanchecker --fresh --verbose Checks.AnalyticCore
'
