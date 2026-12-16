"""Build a deterministic source-and-certificate archive, with SHA-256 hashes."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import single_file

root = Path(__file__).resolve().parents[1]


def files():
    for name in ["README.md", "requirements.txt", "reproduce.py", "dist/PackingProof.lean"]:
        yield name
    for pattern in ("src/*.rs", "src/*.py", "paper/*.tex", "formal/lean-toolchain",
                    "formal/lakefile.toml", "formal/lake-manifest.json", "formal/*.lean",
                    "formal/*/*.lean", "formal/*.md", "interop/*.lean", "interop/*.md",
                    "proofs/*", "log/*.txt",
                    "log/*.md", "results/*", "output/pdf/packing.pdf"):
        for p in (root).glob(pattern):
            if p.is_file() and p.name not in ("Probe.lean", "strategy.md", "formal.txt",
                                             "verify-opt.txt", "root-min.txt", "opt-verify24.txt",
                                             "formal-final.txt", "replay-final.txt"):
                yield p.relative_to(root).as_posix()


def release():
    target = root / "dist" / "packing-research.zip"
    target.parent.mkdir(exist_ok=True)
    single_file.write()
    listing = sorted(set(files()))
    data = {p: (root / p).read_bytes() for p in listing}
    lines = [f"{sha256(b).hexdigest()}  {p}\n" for p,b in data.items()]
    data["SHA256SUMS"] = "".join(lines).encode()
    (root / "SHA256SUMS").write_bytes(data["SHA256SUMS"])
    with ZipFile(target, "w") as z:
        for p,b in data.items():
            info = ZipInfo(p, (2026,12,15,0,0,0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info,b,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(target) as z:
        assert z.testzip() is None
        assert all(z.read(p) == b for p,b in data.items())
    print(f"{len(data)} files, {target.stat().st_size} bytes")
    print(sha256(target.read_bytes()).hexdigest(),target.name)


def verify():
    lines=(root / "SHA256SUMS").read_text().splitlines()
    for row in lines:
        h,p=row.split("  ",1)
        if sha256((root/p).read_bytes()).hexdigest()!=h:
            raise ValueError("SHA-256 mismatch: "+p)
    if single_file.assemble()[0] != single_file.TARGET.read_bytes():
        raise ValueError('Standalone Lean source differs from the modular proof.')
    print("All",len(lines),"hashes and the standalone Lean source verified.")


if __name__ == "__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--verify",action="store_true",help="check the files against SHA256SUMS")
    if ap.parse_args().verify:
        verify()
    else:
        release()
