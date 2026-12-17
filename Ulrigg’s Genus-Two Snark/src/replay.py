"""Convenience entry point. No downloads. Full replay expects all pinned files.
Run at the package root. 'quick' avoids Rust, Lean and all large lists.
"""
import argparse, subprocess, sys, hashlib, gzip
from run import SIZES, ROOT, DATA, OUT, BIN, build, exe, check

def py(script,*args):
    cmd=[sys.executable,f'src/{script}.py',*map(str,args)]
    print(' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)

def small(arms=True):
    py('fetch','--check')
    for s in ['reproduce','verify','switches','cuts','hex_disk','seam','wheels','pentagon']:
        py(s)
    py('returns','--records')
    py('tricheck','--local')
    py('trireport')
    if arms:
        py('collar')
        py('even')
        py('armverify')
    else:
        py('collar','--audit')
        py('rim','--audit')
        py('returns')

def sphere_build():
    for name in ('sphere','fans','cover'):
        subprocess.run(['rustc','--edition','2021','-O','-C','overflow-checks=on',
                        str(ROOT/'src'/(name+'.rs')),'-o',exe(name)],cwd=ROOT,check=True)

def unpack(N):
    # Accept a cached list in the distributed archive. Check its digest before use.
    p=BIN/f'sphere{N}.txt'
    if not p.exists():
        with gzip.open(OUT/f'sphere{N}.txt.gz','rb') as raw,p.open('xb') as f:
            while chunk:=raw.read(1<<20):f.write(chunk)
    import json
    rec=json.loads((OUT/f'lift{N}.json').read_text())
    with p.open('rb') as f:check(hashlib.file_digest(f,'sha256').hexdigest()==rec['sha256'])

def controls(j):
    build(['rotation','screen','recheck','paths','square_audit'])
    py('run','small')
    py('differential')
    py('armrun','--build','--direct',10,18,20,22,24,26,28,'-j',j)
    py('armverify')
    from audit import controls as check_square_controls
    check_square_controls()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['quick','controls','records','rotations','catalogues','spheres','reverse','full'])
    ap.add_argument('-j',type=int,default=4)
    ap.add_argument('--sphere',type=int,default=64)
    ap.add_argument('--deep',action='store_true')
    a=ap.parse_args()
    check(1<=a.j)
    N=a.sphere
    BIN.mkdir(exist_ok=True)
    OUT.mkdir(exist_ok=True)
    if a.mode in ('quick','controls','full','records'):
        small(a.mode in ('quick','records'))
    if a.mode in ('controls','full'):
        controls(a.j)
    if a.mode=='rotations':
        build(['rotation','paths'])
        for test in ('paths','solve'):
            py('run',test,*SIZES,'-j',a.j)
    if a.mode in ('catalogues','full'):
        py('fetch','--all','--check')
        if a.mode!='full':
            build(['rotation','paths','screen','recheck'])
        for test in ('screen','recheck','paths','solve'):
            py('run',test,*SIZES,'-j',a.j)
        py('expand','--build','-j',a.j)
        py('audit','--build','-j',a.j)
        py('cyclic5','both','-j',a.j)
    if a.mode in ('reverse','full'):
        py('triang',13,'--parts',7,'--threshold',10,'-j',a.j)
        py('triang',13,'--name','independent','--parts',9,'--threshold',11,'-j',a.j)
        py('tricheck','--n',13,'--no-build')
        py('triang',20,'--parts',512,'--threshold',12,'--no-build','-j',a.j)
        py('octagons',18)
        py('octagons',18,'--audit')
        py('trireport')
    if a.mode in ('spheres','full'):
        sphere_build()
        py('even','--build')
        py('liftcheck',N,'--generate','--produce')
        py('compare_spheres',N,'--generate')
    if a.mode=='records':
        py('rim')
    if a.mode in ('records','spheres','full'):
        unpack(N)
        py('liftcheck',N,*(['--deep'] if a.deep else []))
    if a.mode in ('records','rotations','full','catalogues'):
        py('metrics','--sphere',N)
    print('Replayed',a.mode,flush=True)
if __name__=='__main__':main()
