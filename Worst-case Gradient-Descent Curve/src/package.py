"""Build a clean, portable archive or compare it with the delivery files.

Run from the project root. No external libraries or downloads are needed.
"""
import argparse
import re
from hashlib import sha256
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "THG-Conjecture-3"
ARCHIVE = ROOT / "output" / (PREFIX+".zip")
PATTERNS = (
    "README.md", "UNSENT_EMAIL.md", ".gitignore", "requirements.txt",
    "notes/statement-map.md", "notes/literature.md", "notes/experiments.md", "src/*.py",
    "lean/README.md", "lean/lean-toolchain", "lean/lakefile.toml",
    "lean/lake-manifest.json", "lean/THG.lean", "lean/KernelReplay.lean",
    "lean/THG/*.lean", "manuscript/*.tex", "output/pdf/note.pdf",
    "results/*.json", "results/*.txt", "results/grid.jsonl.gz",
    "results/certificates/*.json", "results/rational/*.json",
    "results/numerical/*.json", "results/numerical/*.csv",
)


def files():
    items = {}
    for pattern in PATTERNS:
        matches = sorted(ROOT.glob(pattern))
        if not matches:
            raise ValueError(f"Missing project file(s) for {pattern}")
        for p in matches:
            key = p.relative_to(ROOT).as_posix()
            if not p.is_file() or p.is_symlink() or p.resolve() != p:
                raise ValueError(f"Unexpected link or non-file {key}")
            if key in items:
                raise ValueError(f"Duplicate name {key}")
            items[key] = p.read_bytes()
    # A bundle should include the full finite audits and completed proof logs.
    for directory, count in [("results/certificates/",33),("results/rational/",16)]:
        if sum(n.startswith(directory) for n in items)!=count:
            raise ValueError(f"Unexpected contents of {directory}")
    if not items["results/kernel-replay.txt"].decode("utf-8-sig").strip().endswith(
            "Kernel replay complete."):
        raise ValueError("Missing successful proof replay")
    # Catch stale public theorem lists or transcripts after project changes.
    public = re.findall(rb"^#print axioms (THG\.[\w.]+)",
                        items["lean/THG.lean"], re.MULTILINE)
    passed = re.findall(rb"^(THG\.[\w.]+) passed ",
                        items["results/kernel-replay.txt"], re.MULTILINE)
    built = re.findall(rb"'(THG\.[\w.]+)' depends on axioms:",
                       items["results/lean-build.txt"])
    if not (sorted(public) == sorted(passed) == sorted(built)
            and len(set(public)) == len(public)
            and {b"THG.conjecture_three", b"THG.textbook", b"THG.sharp_space"} <= set(public)):
        raise ValueError("The Lean interface and verification records disagree")
    if not items["output/pdf/note.pdf"].startswith(b"%PDF-"):
        raise ValueError("Missing PDF")
    items["SHA256SUMS"] = "".join(
        f"{sha256(items[name]).hexdigest()}  {name}\n"
        for name in sorted(items)).encode("utf-8")
    return {f"{PREFIX}/{name}":items[name] for name in sorted(items)}


def build(items):
    ARCHIVE.parent.mkdir(exist_ok=True,parents=True)
    with zipfile.ZipFile(ARCHIVE,"w") as z:
        for name,content in items.items():
            header = zipfile.ZipInfo(name, (2026,12,15,0,0,0))
            header.create_system = 3
            header.external_attr = 0o100644 << 16
            z.writestr(header,content,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)


def verify(items):
    with zipfile.ZipFile(ARCHIVE) as z:
        if z.namelist()!=list(items):
            raise ValueError("File list mismatch")
        for name,content in items.items():
            if z.read(name)!=content:
                raise ValueError(f"File mismatch: {name}")
    print(f"Verified {len(items)-1} files and SHA256SUMS.")
    print(str(ARCHIVE.relative_to(ROOT)),ARCHIVE.stat().st_size,"bytes")
    print("SHA-256",sha256(ARCHIVE.read_bytes()).hexdigest())


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--verify", action="store_true", help="compare archive and project")
    action.add_argument("--verify-files", action="store_true",
                        help="compare extracted project files to the supplied SHA256SUMS")
    args = parser.parse_args()
    bundle = files()
    if args.verify_files:
        manifest = ROOT / "SHA256SUMS"
        if not manifest.is_file():
            parser.error("--verify-files must be run in the extracted archive")
        if manifest.read_bytes() != bundle[f"{PREFIX}/SHA256SUMS"]:
            raise ValueError("Extracted files do not match SHA256SUMS")
        print(f"Verified {len(bundle)-1} extracted files against SHA256SUMS.")
        raise SystemExit(0)
    if not args.verify:
        build(bundle)
    verify(bundle)
