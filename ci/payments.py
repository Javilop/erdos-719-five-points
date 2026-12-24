"""Reproduce the two-root payment proof and check the omission mask independently."""
from itertools import product
from pathlib import Path
import os, subprocess, tempfile

ROOT = Path(__file__).resolve().parents[1]
def bits(x):
    return [1 << i for i in range(5) if x & (1 << i)]

def masks():
    # I and J are the choices left after the tests on external slots.
    # B is the common list with the first choice on that edge removed.
    seen, missed, surplus = 0, 0, 0
    for i, j, b in product(range(1,32), range(1,32), range(32)):
        explicit = any(x != y or not (x & b) for x in bits(i) for y in bits(j))
        decision = (i | j).bit_count() >= 2 or not ((i | j) & b)
        if explicit != decision:
            raise RuntimeError((i, j, b, explicit, decision))
        seen += 1
        missed += not explicit
        surplus += (not explicit and bool(i & j))
    if (seen, missed, surplus) != (30752, 80, 80):
        raise RuntimeError((seen, missed, surplus))
    print("Omission masks checked:", seen, "infeasible:", missed)
    # First colour 0 is removed. If both roots omit the forced second
    # colour 1, dropping the second colour instead would accept a hole.
    same, common, first, second = 2, 3, 1, 2
    if not (same & common & ~first) or (same & common & ~second):
        raise RuntimeError("The first/second control is ineffective")

def check():
    masks()
    with tempfile.TemporaryDirectory() as tmp:
        dst = Path(tmp)
        src = (ROOT / 'formal/Payments.lean').read_text(encoding="utf-8")
        (dst / 'Payments.lean').write_text(src, encoding="utf-8")
        def run(*cmd):
            return subprocess.run(cmd, cwd=tmp, env=dict(os.environ, LEAN_PATH=tmp),
                                  capture_output=True, text=True, timeout=180)
        out = run('lean', '-j1', '-o', 'Payments.olean', 'Payments.lean')
        expected = (ROOT / 'formal/payments-expected.txt').read_text(encoding="utf-8")
        if out.returncode or out.stdout != expected or out.stderr:
            raise RuntimeError((out.returncode, out.stdout, out.stderr))
        print(out.stdout, end='')
        fresh = run('leanchecker', '--fresh', '-v', 'Payments')
        if fresh.returncode or 'replaying Payments with --fresh' not in fresh.stdout.splitlines():
            raise RuntimeError((fresh.returncode, fresh.stdout, fresh.stderr))
        print(fresh.stdout, end='')
        for old, new in [
            ('i = d.commonFirst\n  externalTest', 'i = d.commonSecond\n  externalTest'),
            ('i = d.second (!r) v)', 'i = d.first (!r) v)'),
            ('d.commonSecond ≠ d.commonFirst', 'd.commonSecond = d.commonFirst'),
            ('i ≠ j) ∨\n    (∀ i, I i', 'i = j) ∨\n    (∀ i, I i'),
        ]:
            if src.count(old) != 1:
                raise RuntimeError(f"Bad mutation target {old!r}")
            (dst/'Altered.lean').write_text(src.replace(old,new), encoding="utf-8")
            trial = run('lean','-j1','Altered.lean')
            errors = trial.stdout + trial.stderr
            if (trial.returncode != 1 or 'Altered.lean:' not in errors or 'error' not in errors
                or 'unexpected token' in errors or 'unknown identifier' in errors):
                raise RuntimeError((old,trial.returncode,errors))
            print("Rejected changed condition:", new.splitlines()[0])

if __name__ == '__main__':
    check()
