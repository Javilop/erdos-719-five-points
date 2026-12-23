#!/usr/bin/env bash
# Run from formal-links/ after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
{
  python3 -B link_controls.py
  python3 -B graph_checks.py
} 2>&1 | tee logs/cases.txt
python3 -B -u verify.py 2>&1 | tee logs/axioms-and-controls.txt
leanchecker -v --fresh LinkGeometry 2>&1 | tee logs/kernel-LinkGeometry.txt
grep -Fxq 'replaying LinkGeometry with --fresh' logs/kernel-LinkGeometry.txt
echo 'Fresh replay of LinkGeometry including imports passed.'
