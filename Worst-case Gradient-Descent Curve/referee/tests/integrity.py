"""Pin the submission, verify each file and optionally make a clean copy."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path, PurePosixPath
import json
import re
import zipfile

ARCHIVE="e334a5a897788da199008777f585c7ad299c2905d00e55cd95a7aaecb0bde121"
PDF="7d5eba28b67851f7265bf2d0d53d855d87a64e651e89c4050e9476e1f8e32b86"
ROOT="THG-Conjecture-3/"
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def digest(buf):
    return sha256(buf).hexdigest()


def inspect(path,live=None,extract=None):
    assert digest(path.read_bytes())==ARCHIVE, "Different submission, check version"
    with zipfile.ZipFile(path) as z:
        assert z.testzip() is None
        ns=z.namelist()
        assert len(ns)==len(set(s.lower() for s in ns))==202
        assert all(s.startswith(ROOT) for s in ns)
        files={s[len(ROOT):]:z.read(s) for s in ns}
    for s in files:
        p=PurePosixPath(s)
        assert p.as_posix()==s and not p.is_absolute() and ".." not in p.parts
        assert "\\" not in s and ":" not in s and s and not s.endswith(".olean")
    manifest=files["SHA256SUMS"].decode("utf-8-sig").splitlines()
    listed={}
    for row in manifest:
        match=re.fullmatch("([a-f0-9]{64})  (.+)",row)
        assert match, row
        h,name=match.groups()
        assert name not in listed
        listed[name]=h
    assert set(listed)==set(files)-{"SHA256SUMS"}
    assert all(digest(files[k])==v for k,v in listed.items())
    assert listed["output/pdf/note.pdf"]==PDF
    if live is not None:
        bad=[s for s in listed if not (live/s).is_file() or (live/s).read_bytes()!=files[s]]
        assert not bad, "Different working files: "+str(bad)
        print(f"All {len(listed)} listed files agree with the working copy.")
    if extract is not None:
        root=extract/ROOT
        root.mkdir(parents=True,exist_ok=False)
        for name,buf in files.items():
            p=root/name
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(buf)
        print("Wrote clean copy",root)
    # Report any suspicious declarations for manual review. No blacklist
    # can replace type checking with pinned statements and whitelisted axioms.
    flags=[]
    lean={k:v.decode("utf-8-sig") for k,v in files.items() if k.endswith(".lean")}
    for k,src in lean.items():
        if k=="lean/KernelReplay.lean":
            continue
        for i,line in enumerate(src.splitlines(),1):
            if re.search(r"\b(sorry|admit|axiom|opaque|unsafe|implemented_by|extern|run_tac|elab|macro|syntax|run_cmd|initialize|native_decide|admitGoal|trustCompiler)\b",line):
                flags.append([k,i,line])
    return dict(archive_sha256=ARCHIVE,zip_entries=len(files),verified_hashes=len(listed),
                folders=Counter(k.split("/")[0] if "/" in k else "(root)" for k in files),
                pdf_sha256=PDF,lean_inputs_including_replay=len(lean),
                textual_scan_excluding_replay=flags)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("archive",type=Path)
    ap.add_argument("--extract",type=Path)
    ap.add_argument("--live",type=Path)
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    info=inspect(a.archive,a.live,a.extract)
    s=json.dumps(info,indent=2,sort_keys=True)
    if a.out:
        a.out.write_text(s+"\n",encoding="utf-8")
    print(s)


if __name__=="__main__":
    main()
