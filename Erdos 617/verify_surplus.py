"""Independently check the planar coverage and replay each surplus box.

Default usage from the project root
    python -B verify_surplus.py

The --coverage-only mode skips the integer inequalities and checks only
the geometry and summary of the ledger. It does not prove the surplus.
"""
from pathlib import Path
import argparse
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
A = 104000
E = 230000
R = 2500
U = 1_000_000
MANIFEST = ROOT / "surplus-boxes.txt"


def coverage(lines):
    records = []
    knots = {0, A+E}
    gap = U
    for i, line in enumerate(lines, 1):
        tag, *fields = line.split()
        assert tag == "pass" and len(fields) == 10, (i, line)
        lo, hi, l, d, t, w, g, s, k, price = map(int, fields)
        assert 0 <= lo <= hi <= A+E and 0 <= l <= d <= hi
        assert t >= min(d, 3*A+E-lo-l) and 0 <= t <= d
        assert 0 <= price <= U and 0 <= k <= 3 and min(w,g,s) >= U
        gap = min(gap, price)
        knots.update((lo,hi))
        records.append((lo,hi,l,d))
    # For each closed vertical strip require a cover even of its
    # rectangular hull through the maximum of min(b, 2*A+E-b).
    q = sorted(knots)
    for left, right in zip(q, q[1:]):
        need = min(2*right, 2*(2*A+E-left), 2*A+E)
        spans = sorted((l,d) for lo,hi,l,d in records if lo<=left and right<=hi)
        tip = 0
        for l,d in spans:
            if l > tip:
                break
            tip = max(tip,d)
        assert 2*tip >= need, (left, right, tip, need)
    return len(records), len(q)-1, gap


def main():
    if not __debug__:
        raise ValueError("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coverage-only", action="store_true")
    parser.add_argument("--manifest", type=Path, default=MANIFEST)
    options = parser.parse_args()
    rows = options.manifest.read_text(encoding="ascii")
    count, strips, gap = coverage(rows.splitlines())
    print("Geometry passed on", count, "boxes and", strips, "strips", flush=True)
    if options.coverage_only:
        print("Skipped all numerical inequalities")
        return
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/("surplus.exe" if os.name == "nt" else "surplus")
        subprocess.run(["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes",
                        str(ROOT/"surplus.rs"), "-o", str(exe)], check=True)
        rec = subprocess.run([str(exe), "--replay"], input=rows, text=True,
                             check=True, stdout=subprocess.PIPE)
        expected = (f"Replayed {count} boxes with minimum reported slack {gap} "
                    f"at R={R} / {U} and a={A}")
        assert rec.stdout.strip() == expected, rec.stdout
        print(expected)


if __name__=="__main__":
    main()
