"""Retrieve pinned public inputs. Existing files are compared, never overwritten."""
import argparse, hashlib, os
from pathlib import Path
from urllib.request import Request, urlopen
from run import DATA, catalog, SIZES, check

ULRIGG='c9f1485718e1a53dd5e947d3d1c725e4fdeaf012'
RAW='https://raw.githubusercontent.com/austinulrigg/grunbaum-edge-coloring-conjecture/'
HOG='https://houseofgraphs.org/data/snarks/Generated_graphs.'

def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def get(path,url,digest,check_only,remote=False):
    if path.exists():
        check(sha(path)==digest,'local checksum mismatch '+str(path))
        if not remote:
            print(path.name,'OK',flush=True)
            return
    elif check_only:
        raise FileNotFoundError(path)
    print(url,flush=True)
    path.parent.mkdir(exist_ok=True,parents=True)
    tmp=path.with_name(path.name+f'.download-{os.getpid()}')
    req=Request(url,headers={'User-Agent':'torus-gluing-reproducibility/1.0','Accept-Encoding':'identity'})
    with urlopen(req,timeout=180) as rx, tmp.open('xb') as f:
        while block:=rx.read(1<<20):f.write(block)
    try:
        check(sha(tmp)==digest,'download checksum mismatch '+url)
        if path.exists():
            check(sha(path)==digest)
        else:
            # Hard link creates a new directory entry only if the name is free.
            os.link(tmp,path)
    finally:
        tmp.unlink()
    print(path.name,'verified',flush=True)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--check',action='store_true',help='offline only')
    ap.add_argument('--all',action='store_true',help='include the large catalogues')
    ap.add_argument('--cyc5',action='store_true',help='also get order 38 with cyclic connectivity five')
    ap.add_argument('--supplement',action='store_true',help='compare the small files with the pinned remote copy')
    ap.add_argument('orders',type=int,nargs='*')
    args=ap.parse_args()
    check(not (args.check and args.supplement))
    for row in (DATA/'supplement.sha256').read_text().splitlines():
        digest,rel=row.split()
        get(DATA/'ulrigg'/rel,RAW+ULRIGG+'/'+rel,digest,args.check,args.supplement)
    digests={file:sha for sha,file in map(str.split,(DATA/'sha256.txt').read_text().splitlines())}
    sizes=list(SIZES) if args.all else args.orders or [n for n in SIZES if n<=28]
    for n in sizes:
        check(n in SIZES)
        p=catalog(n)
        get(p,HOG+p.name,digests[p.name],args.check)
    if args.all or args.cyc5:
        from cyclic5 import PARENT,DIGEST
        get(PARENT,HOG.replace('/Generated_graphs.','/cyc5/Generated_graphs.')+PARENT.name,DIGEST,args.check)
if __name__=='__main__':main()
