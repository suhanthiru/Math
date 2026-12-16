"""Generate or independently check one complete size at a time. Run from EFX."""
import argparse, concurrent.futures, gzip, hashlib, json, os, subprocess, sys, tempfile
from pathlib import Path

def triples(t):
    return [(a,b,t-a-b) for a in range(1,t) for b in range(1,a+1) if 1 <= t-a-b <= b]

def one(m):
    a,b,c = m
    file = directory / f"cert_n4_{a}_{b}_{c}.json.gz"
    if args.action == "generate":
        exe = Path("generate.exe" if os.name == "nt" else "generate").resolve()
        p = subprocess.run([str(exe),str(a),str(b),str(c)],capture_output=True,check=True)
        raw = p.stdout
        msg = p.stderr.decode().strip()
        output = gzip.compress(raw,compresslevel=6,mtime=0)
        if file.exists() and gzip.decompress(file.read_bytes()) != raw:
            raise ValueError(f"existing certificate differs: {file}")
        if not file.exists():
            file.write_bytes(output)
    else:
        raw = gzip.decompress(file.read_bytes())
        obj = json.loads(raw)
        if obj['n'] != 4 or obj['m'] != list(m) or obj.get("chores", False):
            raise ValueError(file)
        del obj
        with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
            path = Path(tmp) / (file.stem)
            path.write_bytes(raw)
            checker = 'verify_cert.py' if args.action=='primal' else 'verify2.py'
            cmd = [sys.executable, "atashbar/"+checker, str(path)]
            if args.action == 'dual':
                cmd += [str(args.samples)]
            p = subprocess.run(cmd,capture_output=True,text=True)
            if p.returncode: raise RuntimeError(f"{m}\n{p.stdout}\n{p.stderr}")
            msg = p.stdout.strip().replace(str(path),file.stem)
    return msg+" sha256="+hashlib.sha256(raw).hexdigest()

if __name__=='__main__':
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Atashbar checkers require assertions")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=["generate","primal","dual"])
    parser.add_argument("total",type=int)
    parser.add_argument("--jobs",type=int,default=3)
    parser.add_argument("--samples",type=int,default=0)
    args=parser.parse_args()
    directory=Path(f'certs{args.total}')
    directory.mkdir(exist_ok=True)
    tasks=triples(args.total)
    if not tasks: raise ValueError("No triples")
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for result in pool.map(one,tasks):
            print(result,flush=True)
    print(args.action, "complete for",len(tasks),"triples of total", args.total)
