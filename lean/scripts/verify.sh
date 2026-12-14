#!/bin/sh
# Run from a checkout with the pinned Lean distribution and Mathlib revision.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ "${SEQUENTIAL:-0}" = 1 ]; then sh scripts/build-sequential.sh; fi
lake build '+Favard:olean'
lake env lean --version
lake env lean -j1 -DElab.async=false Checks/Axioms.lean
lake env lean -j1 -DElab.async=false Checks/Original.lean
python3 -B scripts/generate_cover.py ../computation/results --check
python3 -B scripts/check_dual_source.py
python3 -B scripts/check_spline_source.py
python3 -B scripts/check_lagged_source.py
python3 -B scripts/check_lagged_positive_source.py
python3 -B scripts/check_lagged_schedule.py ../computation Favard/LaggedScheduleData.lean
# Reuse the same imported environment for all independently typed statements.
set -- Checks/Lower.lean Checks/Reduction.lean Checks/Order.lean Checks/Rates.lean \
  Checks/Directional.lean Checks/Density.lean Checks/Localized.lean Checks/Compact.lean \
  Checks/Advances.lean Checks/ShellEstimates.lean Checks/ShiftedIntervalEstimates.lean Checks/RefinedWeakLate.lean \
  Checks/ExteriorCoverage.lean
mkdir -p .lake
audit_dir=$(mktemp -d "$PWD/.lake/paper-audit.XXXXXXXX")
trap 'rm -f "$audit_dir/plain.lean" "$audit_dir/independent.lean"; rmdir "$audit_dir"' EXIT
python3 -B scripts/assemble_audits.py --plain "$@" > "$audit_dir/plain.lean"
lake env lean -j1 -DElab.async=false "$audit_dir/plain.lean"
if [ -n "${AUDIT_RUNNER:-}" ]; then
  python3 -B scripts/assemble_audits.py "$@" > "$audit_dir/independent.lean"
  sh "$AUDIT_RUNNER" "$audit_dir/independent.lean"
else
  echo 'Independent statement audit skipped. Set AUDIT_RUNNER to run_theorem_audit.sh.'
fi
if [ "${FRESH_REPLAY:-1}" = 1 ]; then
  lake env leanchecker --fresh Favard
else
  echo "Fresh kernel replay skipped by FRESH_REPLAY=0."
fi
