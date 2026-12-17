"""Rerun all seven-group keys without any linear pivot pricing.

Requires Python 3.10+ with assertions, rustc 1.87+ and a linker.
The row tests are shared with the archived calculation. This rerun bypasses
the family of early pricing cuts and uses a second input enumeration.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from cluster617.check import independent_manifest, packing
from verify_seven_archive import verify


def replay(exe, keys, totals):
    data = "".join(" ".join(map(str,key))+"\n" for key in keys).encode()
    lines = subprocess.check_output([str(exe)], input=data).splitlines()
    at = iter(json.loads(line) for line in lines)
    for key in keys:
        assert next(at) == [0, list(key), packing(key[0])]
        row = next(at)
        if row[0] == 1:
            raise ArithmeticError("Unexpected surviving vector", key, row)
        status, a, b = row
        assert status == 2 and len(a) == len(b) == 8
        assert a[6:] == [0, 0] and b[7] == 0
        assert all(type(x) is int and x >= 0 for x in a+b)
        assert a[0] == a[1] <= 1
        assert a[2:] == sorted(a[2:], reverse=True) and b == sorted(b, reverse=True)
        totals[:] = [x+y for x,y in zip(totals, a+b)]
    assert next(at) == [3,len(keys)] and next(at,None) is None


def main():
    if not __debug__:
        raise ValueError("Enable assertions")
    root = Path(__file__).resolve().parent
    verify(root/"development"/"seven-ledger.tgz")
    keys = independent_manifest()
    counts = [0]*16
    seen = 0
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/("audit.exe" if os.name=="nt" else "audit")
        subprocess.run(["rustc", "--edition=2021", "--cfg", "audit",
                        "-O", "-C", "overflow-checks=yes",
                        str(root/"cluster617"/"seven.rs"), "-o", str(exe)], check=True)
        for lam in range(20):
            group = [k for k in keys if k[0]==lam]
            for i in range(0, len(group), 192):
                batch = group[i:i+192]
                replay(exe, batch, counts)
                seen += len(batch)
                print("Through pivot sum",lam,"checked",seen,
                      "pivot stages",counts[:8],"traces",counts[8:],flush=True)
    assert seen == len(keys) and counts[2] >= 437680 and counts[8] >= 6028027
    print("Passed", seen, "keys without the linear pricing step")


if __name__=="__main__":
    main()
