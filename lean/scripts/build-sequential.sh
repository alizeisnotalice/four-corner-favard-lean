#!/bin/sh
# Geometric and analytic files import overlapping parts of Mathlib. Build
# modules in topological order to avoid parallel compiler memory spikes.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ "$#" -eq 0 ]; then
  modules=$(python3 -B scripts/package.py --module-order)
  set -- $modules
fi
for mod in "$@"; do
  echo "Building Favard.$mod"
  lake build "+Favard.$mod:olean"
done
