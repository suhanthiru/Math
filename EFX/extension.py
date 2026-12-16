"""Generate or certify every residual case of the unbounded multiplicity theorem."""
import sys, argparse, subprocess, gzip, hashlib, json, os
from pathlib import Path

R, H = 3, 6
OUT = Path('extension')

def bases():
    # After removing distinct favorites, some type has 1..3 copies.
    for a in range(H,H+4):
        for b in range(1,a+1):
            for c in range(1,min(3,b)+1):
                yield (a,b,c)

def solve(m):
    exe = Path('generate.exe' if os.name=='nt' else 'generate').resolve()
    p = subprocess.run([str(exe), *map(str,m),str(R),str(H)],capture_output=True)
    if p.returncode:
        print('FAILED', m, p.stderr.decode().strip(),flush=True)
        return False
    raw = p.stdout
    file = path(m)
    if file.exists() and gzip.decompress(file.read_bytes()) != raw:
        raise ValueError(f"existing tree differs {m}")
    if not file.exists():
        file.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
    print(p.stderr.decode().strip(),flush=True)
    return True

def path(m):
    return OUT / ('r3_h6_'+'_'.join(map(str,m))+'.json.gz')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['generate','check'])
    args=parser.parse_args()
    OUT.mkdir(exist_ok=True)
    if args.action=='generate':
        status=[solve(m) for m in bases()]
        if not all(status): raise SystemExit(f"failed {status.count(False)} trees")
        print("Generated",len(status),"trees")
        return
    from independent.extend_primal import verify
    from extension_dual import check
    L=C=D=N=0
    if set(OUT.glob('*.json.gz')) != {path(m) for m in bases()}:
        raise ValueError("wrong set of extension files")
    for m in bases():
        raw = gzip.decompress(path(m).read_bytes())
        header,l,c,d=verify(raw,R,H)
        if header!=m or (l,c,d)!=check(json.loads(raw),m,R,H):
            raise ValueError(f"checkers disagree for {m}")
        print(m,l,c,d,hashlib.sha256(raw).hexdigest(),flush=True)
        L+=l; C+=c; N+=1; D=max(D,d)
    print(f"PASS {N} trees {L} leaves {C} conditions max depth {D}")

if __name__=='__main__': main()
