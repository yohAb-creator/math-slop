"""Run the finite checks and compile the four formal developments in dependency order.

Run under a Lean 4.19 environment with Mathlib 4.19 available on LEAN_PATH.
A convenient invocation in a matching Mathlib project is
    lake env python /path/to/check_unit_fraction_papers.py
No Python dependencies other than the standard library are needed.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

SRC = Path(__file__).resolve().parent


def check_all():
    if not __debug__:
        raise RuntimeError('Run the checks without Python optimization.')
    for name in ("critical_groups_check", "fano_equality_check", "fano_volume_check",
                 "polynomial_cover_check"):
        subprocess.run([sys.executable, "-B", str(SRC / (name + ".py"))], check=True)
    # Keep the inherited work directory, so that paths set by lake env remain valid.
    # Keep compiled modules alongside the extracted sources. Native Lean may not
    # be able to write into an application-specific Windows TEMP directory.
    with tempfile.TemporaryDirectory(prefix=".unit-build-", dir=SRC) as d:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            p for p in [d, env.get("LEAN_PATH")] if p)
        for name in ("CriticalCyclic", "FanoMultiplicity", "FanoVolume",
                     "PolynomialCovers", "CheckUnitFractions"):
            print(f"Checking {name}", flush=True)
            result = subprocess.run(
                ["lean", "-R", str(SRC), "-o", str(Path(d) / (name + ".olean")),
                 str(SRC / (name + ".lean"))],
                env=env, capture_output=True, text=True, encoding="utf-8")
            print(result.stdout, result.stderr, flush=True)
            result.check_returncode()
            if "sorryAx" in result.stdout or "sorryAx" in result.stderr:
                raise ValueError("Unexpected proof placeholder")
    print("Finite tests and all four Lean goals passed.")


if __name__ == "__main__":
    check_all()
