#!/bin/sh
# Check the user-facing theorem against a separate transcription of the sets
# and the coefficient. Optional argument is an existing trusted Lean object root.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
if [ "$#" -eq 0 ]; then
  lake build '+Favard.Results:olean'
  lake env lean -j1 -DElab.async=false Checks/Original.lean
else
  test "$#" -eq 1 && test -s "$1/Favard/Results.olean" || exit 2
  lake env sh -ec '
    export LEAN_PATH="$1:$LEAN_PATH"
    lean -j1 -DElab.async=false Checks/Original.lean
  ' check-results "$1"
fi
