"""Build or check a distribution of this referee report.

By default, verify the unpacked copy against SHA256SUMS. To package the
fixed file selection, pass --build PATH.zip in the source tree.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import re

if not __debug__:
    raise RuntimeError("Assertions are required")

ROOT=Path(__file__).resolve().parent.parent
PREFIX="THG-referee-audit/"
PATTERNS=("README.md","target.md","requirements.txt","lean/*.lean","tests/*.py",
          "results/*.json","results/*.txt","report/*.tex","report/referee.pdf","report/locality.pdf",
          "report/clarifications.patch")


def digest(x):
    return sha256(x).hexdigest()


def payload():
    out={}
    for pattern in PATTERNS:
        group=sorted(ROOT.glob(pattern))
        assert group,pattern
        for path in group:
            rel=path.relative_to(ROOT).as_posix()
            assert path.is_file() and not path.is_symlink()
            assert re.fullmatch(r"[a-zA-Z0-9_./-]+",rel) and ".." not in rel
            assert rel not in out
            out[rel]=path.read_bytes()
    assert len(set(i.lower() for i in out))==len(out)
    return dict(sorted(out.items()))


def main():
    p=ArgumentParser()
    p.add_argument("--build",type=Path)
    p.add_argument("--zip",type=Path,help="also compare the original ZIP against this tree")
    args=p.parse_args()
    data=payload()
    manifest="".join(digest(v)+"  "+k+"\n" for k,v in data.items()).encode("ascii")
    if args.build:
        assert args.build.suffix==".zip"
        (ROOT/"SHA256SUMS").write_bytes(manifest)
        with ZipFile(args.build,"w",compression=ZIP_DEFLATED,compresslevel=9) as z:
            for k,v in {**data,"SHA256SUMS":manifest}.items():
                zi=ZipInfo(PREFIX+k,(2026,12,15,0,0,0))
                zi.compress_type=ZIP_DEFLATED
                zi.create_system=3
                zi.external_attr=0o100644<<16
                z.writestr(zi,v,compresslevel=9)
        args.zip=args.build
    assert (ROOT/"SHA256SUMS").read_bytes()==manifest
    print("Verified",len(data),"payloads against SHA256SUMS.")
    if args.zip:
        with ZipFile(args.zip) as z:
            assert z.testzip() is None
            names=z.namelist()
            assert len(names)==len(set(names))==len(data)+1
            for k,v in {**data,"SHA256SUMS":manifest}.items():
                assert z.read(PREFIX+k)==v
        print("Verified",len(names),"ZIP members, including manifest.")
        print("Archive SHA-256",digest(args.zip.read_bytes()))


if __name__=="__main__":
    main()
