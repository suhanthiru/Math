"""Replay the local proof snapshot with Nanoda. Standard library only.

This checks an already elaborated, pinned stream. The separate statement
stream was exported in the original audit. Here its independently recorded
digest is compared with the leading bytes. Rebuild with lean_suite.py to
test the passage from the Lean sources to the streams again.
"""
from argparse import ArgumentParser
from hashlib import sha256
import gzip
from pathlib import Path
import subprocess
import sys

# File size and SHA-256, in bytes, of the reviewed exports.
PREFIX = (91896972, "1f8f1d5342075b07c2454b392c44cc2294b56fcf8179671617accb025ec688ba")
JOINT = (175017836, "e963172859e28bbcf92fadc2be3af84bb50f75cb3b8e17b5bd3d0907a39922c6")
GZIP = (28438647, "11609478b1f73a78ae9c738b5a2bb7616f1d0a057861c03cd0e393e5b55d0270")


def check(n, h, spec, name):
    if (n, h.hexdigest()) != spec:
        raise ValueError("Bad size or SHA-256 for " + name)
    print(name, n, h.hexdigest(), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    p.add_argument("work",type=Path,help="a new directory with space for 450 MB")
    p.add_argument("--checker",default="nanoda_bin",help="compiled Nanoda executable")
    a=p.parse_args()
    if a.archive.stat().st_size!=GZIP[0]:
        raise ValueError("Wrong size of compressed artifact")
    with a.archive.open("rb") as source:
        h=sha256()
        while data:=source.read(1<<20):
            h.update(data)
        check(source.tell(), h, GZIP, "gzip")
        source.seek(0)
        a.work.mkdir(exist_ok=False,parents=True)
        hp=sha256()
        hj=sha256()
        small=a.work/"statement.ndjson"
        large=a.work/"joint.ndjson"
        with gzip.GzipFile(fileobj=source,mode="rb") as f, small.open("xb") as s, large.open("xb") as j:
            while block:=f.read(1<<20):
                if j.tell()+len(block)>JOINT[0]:
                    raise ValueError("Uncompressed export exceeds its expected length")
                prefix=block[:max(0,PREFIX[0]-j.tell())]
                hp.update(prefix)
                hj.update(block)
                s.write(prefix)
                j.write(block)
            check(s.tell(), hp, PREFIX, "isolated-target digest on prefix")
            check(j.tell(), hj, JOINT, "all proof terms")
    script=Path(__file__).with_name("cross_kernel.py")
    subprocess.run([sys.executable,"-I","-S",str(script),str(a.work),
                    "--source","--extras","--gap","--kink","--control","--reuse",
                    "--checker",a.checker],check=True)
    print("Offline replay of the checked snapshot passed.")


if __name__=="__main__":
    main()
