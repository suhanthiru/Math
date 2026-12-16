"""Archive a verified build and/or compare an already archived stream."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip
import json
import shutil


if not __debug__:
    raise RuntimeError("Assertions are required")
ROOT=Path(__file__).resolve().parent.parent
RESULT=ROOT/"results"


def fingerprint(src):
    h=sha256()
    n=0
    while chunk:=src.read(1024**2):
        n+=len(chunk)
        h.update(chunk)
    return {"bytes":n,"sha256":h.hexdigest()}


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path,help="THG-independent-proof.ndjson.gz")
    p.add_argument("--from-build",type=Path,help="working folder containing the verified stream")
    p.add_argument("--record",action="store_true",help="save the digest of an initial build")
    args=p.parse_args()
    summary=json.loads((RESULT/"summary.json").read_bytes())
    raw={a:summary[a] for a in ("bytes","sha256")}
    path=args.archive
    if args.from_build:
        src=args.from_build/"independent.ndjson"
        with src.open("rb") as f:
            assert fingerprint(f)==raw
        with src.open("rb") as f,path.open("xb") as out:
            with gzip.GzipFile(fileobj=out,mode="wb",compresslevel=9,mtime=0,filename="") as g:
                shutil.copyfileobj(f,g,1024**2)
    with gzip.open(path,"rb") as f:
        assert fingerprint(f)==raw
    with path.open("rb") as f:
        paired={"stream":raw,"gzip":fingerprint(f)}
    data=RESULT/"digest.json"
    if args.record:
        assert args.from_build
        data.write_bytes((json.dumps(paired,sort_keys=True,indent=2)+"\n").encode("ascii"))
    archived=json.loads(data.read_bytes())
    assert archived["stream"]==paired["stream"]
    if args.from_build and archived["gzip"]!=paired["gzip"]:
        print("Compressed representation varies. The uncompressed stream matches.")
    else:
        assert archived==paired
    print(json.dumps(paired,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
