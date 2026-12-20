"""Reproduce the two independent finite checks and exercise their failure paths."""
from pathlib import Path
import json
import os
import shlex
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def run(cmd, failure=None):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       cwd=ROOT, text=True, timeout=300)
    if failure is not None:
        if p.returncode != 1 or p.stderr.strip() != "FAIL " + failure:
            raise RuntimeError((cmd, p.returncode, p.stdout, p.stderr))
        print("rejected  " + failure, flush=True)
    else:
        if p.returncode:
            raise RuntimeError((cmd, p.returncode, p.stdout, p.stderr))
        print(p.stdout.strip(), flush=True)
        return p.stdout


def check():
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "verify"
        run([os.environ.get("CXX","c++"), "-std=c++20", "-O3",
             "-Wall", "-Wextra", *shlex.split(os.environ.get("CXXFLAGS", "")),
             "verify.cpp", "-o", str(binary)])
        cert = ROOT / "certificate.txt"
        output = run([binary, cert])
        if not output.endswith("OK\n"):
            raise ValueError("the C++ check is incomplete")
        result = json.loads(run(["node","five-any.js"]))
        if (result["single"]["profiles"] != 175 or
                result["numeric"] != {"total": 1660, "margin": 91}):
            raise ValueError("different numerical totals")
        bad = Path(work) / "changed.txt"
        items = cert.read_text(encoding="ascii")
        for old,new,reason in [
            ("V 2100 18669","V 2100 90000","conditional drop"),
            ("V 3313 0","V 3313 1","paired correction"),
            ("C 14 1 0 5077 2161 6374 0 46525 58506 0",
             "C 14 1 0 0 0 0 0 0 0 0","positive vertex margin"),
            ("C 18 1 0","C 16 1 0","duplicate parameter row"),
            ("C 18 1 0","C 18 3 0","uncovered parameter row"),
            ("R 416 0 0","R -1 0 0","negative soft edge correction"),
            ("C 19 1 0 0 0 0 0 0 0 0","C 19 1 0 0 0 0 0 0 0 1","parity range"),
            ("C 19 1 0 0 0 0 0 0 0 0","C 19 1 0 0 0 0 0 0 1 0","fourth-degree bound"),
            ("C 17 1 0 0 0 0 0 0 36328 0","C 17 1 0 1 0 0 0 0 36328 0","medium indicator range"),
            ("V 3400 -9121", "V 3401 -9121", "missing V")
        ]:
            if old not in items:
                raise ValueError(old)
            bad.write_text(items.replace(old,new,1), encoding="ascii")
            run([binary, bad, "--numeric"],reason)
        print("Both implementations passed. All ten damaged inputs were rejected.")


if __name__ == "__main__":
    check()
