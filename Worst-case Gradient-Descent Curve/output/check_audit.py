"""Verify the frozen THG review bundle without executing any archived code.

This checks integrity and the shared target. It is NOT a kernel replay.
For a kernel replay use the separate instructions in each source archive.
Run beside the three ZIP files. The two .gz proof streams are optional
unless --streams is given. --workspace compares the live source files too.
"""
from argparse import ArgumentParser
from pathlib import Path, PurePosixPath
from hashlib import sha256
from zipfile import ZipFile
import gzip
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
HERE=Path(__file__).resolve().parent
ZIP=[
    ("THG-Conjecture-3",201,"e334a5a897788da199008777f585c7ad299c2905d00e55cd95a7aaecb0bde121","."),
    ("THG-referee-audit",115,"6526d42b181d2a697fad0503c544b8ae7dc843a25e5b8466e769df83be9abadf","referee"),
    ("THG-independent",43,"c3de535bff7cc97383d4d36067440d45adb6bac7db9ee46bf9e9d62e61b611be","independent")
]
TERMS=[
    ("THG-referee-proof.ndjson.gz",
     "11609478b1f73a78ae9c738b5a2bb7616f1d0a057861c03cd0e393e5b55d0270",175017836,
     "e963172859e28bbcf92fadc2be3af84bb50f75cb3b8e17b5bd3d0907a39922c6"),
    ("THG-independent-proof.ndjson.gz",
     "f15a4a621678b6dd34830755114a31e3eee765f9d1f5620a629cb017cacbe670",153334001,
     "a93b3b44954d833eab270025bc78fa997064f034791e733ae2430813fba9fa56")
]
N=91896972
TARGET="1f8f1d5342075b07c2454b392c44cc2294b56fcf8179671617accb025ec688ba"


def digest(blob):
    return sha256(blob).hexdigest()


def archive(item,workspace):
    key,n,want,directory=item
    path=HERE/(key+".zip")
    assert digest(path.read_bytes())==want,path
    prefix=key+"/"
    with ZipFile(path) as f:
        names=f.namelist()
        assert len({s.casefold() for s in names})==len(names)==n+1
        assert f.testzip() is None
        data={}
        manifest=f.read(prefix+"SHA256SUMS").decode("ascii")
        for line in manifest.splitlines():
            expected,name=line.split("  ",1)
            assert re.fullmatch("[a-f0-9]{64}",expected)
            assert name not in data and name!="SHA256SUMS"
            rel=PurePosixPath(name)
            assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in name and ":" not in name
            blob=f.read(prefix+name)
            assert digest(blob)==expected,name
            if workspace:
                local=HERE.parent/directory/rel
                assert local.read_bytes()==blob,local
            data[name]=blob
        assert len(data)==n
        assert set(names)=={prefix+k for k in [*data,"SHA256SUMS"]}
    print(path.name,n,"payloads OK",flush=True)
    return data


def compare_statements(a,b):
    for mod in ("AuditTarget","AuditDomain","AuditEquiv","AuditRate","AuditSource"):
        key="lean/"+mod+".lean"
        assert a[key]==b[key],mod
    reports=[a["results/expanded.txt"],b["results/types.txt"]]
    text=[r.decode("utf-8-sig").replace("\r","").splitlines() for r in reports]
    assert text[0][:102]==text[1][:102]
    assert all("def "+c in "\n".join(text[0][:102]) for c in
        ("Referee.Space",*("Referee.Source."+s for s in (
          "epi","subgradient","Smooth","rhs","Claim","Outcomes","Tight"))))
    for lines,up,att in zip(text,("Referee.Source.claim_checked","CheckGD.all_runs"),
            ("Referee.Source.tight_checked","CheckGD.attained")):
        assert lines[102]=="theorem "+up+" : Referee.Source.Claim := _"
        assert lines[104]=="theorem "+att+" : Referee.Source.Tight := _"
    assert TARGET in a["results/offline.txt"].decode("utf-8-sig")
    assert TARGET in b["results/build.txt"].decode("utf-8-sig")
    print("Five source files and 102 lines of external target definitions agree.")
    print("Each transcript reports proofs of Referee.Source.Claim and Referee.Source.Tight.")


def streams():
    paths=[HERE/k[0] for k in TERMS]
    for p,t in zip(paths,TERMS):
        assert digest(p.read_bytes())==t[1],p
    h=sha256()
    with gzip.open(paths[0],"rb") as first,gzip.open(paths[1],"rb") as second:
        todo=N
        while todo:
            buf=first.read(min(1<<20,todo))
            assert buf and second.read(len(buf))==buf
            h.update(buf)
            todo-=len(buf)
        assert h.hexdigest()==TARGET
        print("Frozen statement is byte-identical in both streams.")
        print("Matched bytes",N,"SHA256",TARGET)
        for f,spec in zip((first,second),TERMS):
            n=N
            s=h.copy()
            while block:=f.read(1<<20):
                s.update(block)
                n+=len(block)
            assert (n,s.hexdigest())==spec[2:]
            print(spec[0],n,"expanded bytes OK")


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--workspace",action="store_true",help="check the working files above output/")
    p.add_argument("--streams",action="store_true",help="require both term snapshots")
    args=p.parse_args()
    _,a,b=(archive(z,args.workspace) for z in ZIP)
    if args.workspace:
        print("All 359 archived payloads agree with the workspace.")
    compare_statements(a,b)
    if args.streams or all((HERE/k[0]).is_file() for k in TERMS):
        streams()
    else:
        print("Skipped term comparison. Supply both .ndjson.gz files to enable it.")
    print("Integrity and target comparison complete. No type checker was invoked by this command.")


if __name__=="__main__":
    main()
