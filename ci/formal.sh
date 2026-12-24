#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F 'version 4.33.1'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp formal/Two.lean formal/expected.txt "$work/"
(
  cd "$work"
  export LEAN_PATH="$work"
  lean -j2 -o Two.olean Two.lean | tee axioms.txt
  diff -u expected.txt axioms.txt
  leanchecker --fresh -v Two | tee replay.txt
  grep -Fqx 'replaying Two with --fresh' replay.txt
  python3 -B - <<'PY'
from pathlib import Path
import subprocess
source = Path('Two.lean').read_text(encoding="utf-8")
for old, new in [
    ('p ≤ j+9 → ∀ u', 'p ≤ j+10 → ∀ u'),
    ('(top : Bound hit A p) : Costs hit A (r*p) :=',
     '(top : Bound hit A p) : Costs hit A (r*p-1) :='),
    ('Costs hit (Closed hit A f m) (3*m) :=',
     'Costs hit (Closed hit A f m) (2*m) :='),
]:
    if source.count(old) != 1:
        raise ValueError(old)
    Path('Changed.lean').write_text(source.replace(old, new), encoding="utf-8")
    trial = subprocess.run(['lean', '-j2', 'Changed.lean'], capture_output=True,
                           text=True, timeout=120)
    if (trial.returncode != 1 or 'Changed.lean:' not in trial.stdout
        or 'error' not in trial.stdout or 'unexpected token' in trial.stdout):
        raise SystemExit((trial.returncode, trial.stdout, trial.stderr))
    print("Rejected altered statement", new)
PY
)
python3 -B ci/payments.py
