#!/usr/bin/env python3
"""Unified reproducibility runner for the discrete Euler column paper."""

import subprocess
import sys
from pathlib import Path


def main() -> int:
    code_dir = Path(__file__).resolve().parent
    scripts = [
        code_dir / "verify.py",
        code_dir / "verify_boundary_scan.py",
    ]
    for script in scripts:
        print(f"=== Running {script.name} ===", flush=True)
        res = subprocess.run([sys.executable, "-B", str(script)], check=False)
        if res.returncode != 0:
            print(f"FAIL: {script.name} exited with {res.returncode}", file=sys.stderr)
            return res.returncode
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
