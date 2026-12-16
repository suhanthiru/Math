"""Exhaustion of the octagon left by a tetrahedron or a four-wheel."""
from run import BIN, ROOT, OUT, exe, check
from triang import build
import argparse, json, subprocess, time

def read(path):
    return json.loads(path.read_bytes())

def path(h):
    return OUT/f'octagon{h}.json'

def validate(r,h):
    check(r['h']==h)
    check(r['raw']==r['disks']+r['rejected'])
    check(r['disks']//8<=r['chosen']<=r['disks'])
    check(r['zero']+r['one']+r['more']==r['chosen'])
    check(r['processed']==r['zero']+r['one'])
    check(r['hits']==0 and r['k4']==r['zero'])
    check(r['k5a']==(3*h+5)*r['zero']+2*r['one'])
    check(0<=r['k5b']<=5*h*r['zero'] and r['k5b']%5==0)
    check(r['k4']<=r['extra']<=r['k4']+r['k5a']+r['k5b'])

def search(h):
    start=time.time()
    z=subprocess.run([exe('octagons'),str(h),'4'],capture_output=True)
    if z.stdout or z.returncode:
        f=BIN/f'octagon{h}.err'
        f.write_bytes(z.stdout+b'\n'+z.stderr)
        raise RuntimeError(f'Check {f}')
    first,second=z.stderr.decode().splitlines()
    fields=second.split()[:-2]
    r=dict(h=h,**dict(zip(fields[::2],map(int,fields[1::2]))))
    check(int(first.split()[7])==r['raw'])
    validate(r,h)
    if path(h).exists():check(read(path(h))==r)
    path(h).write_text(json.dumps(r,indent=2)+'\n')
    print(r,round(time.time()-start,1),'s',flush=True)

def compare(n,record=False):
    target=OUT/f'polygons{n}.txt'
    if not record:
        build('oct_count')
        raw=subprocess.check_output([exe('oct_count'),str(n)])
        if target.exists():check(raw==target.read_bytes())
        target.write_bytes(raw)
    lines=target.read_text().splitlines()
    check(len(lines)==n+1)
    for h,line in enumerate(lines):
        j,*p=map(int,line.split())
        check(h==j and len(p)==7)
        if h:
            r=read(path(h))
            validate(r,h)
            check(r['disks']==p[-1])
    print('Independent disk counts agree through',n,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('h',type=int,help='number of interior vertices, inclusive')
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--no-build',action='store_true')
    p.add_argument('--resume',action='store_true')
    p.add_argument('--records',action='store_true')
    p.add_argument('--audit',action='store_true')
    a=p.parse_args()
    check(1<=a.first<=a.h<=20)
    if a.audit or a.records:compare(a.h,a.records)
    else:
        OUT.mkdir(exist_ok=True)
        BIN.mkdir(exist_ok=True)
        if not a.no_build:build('octagons')
        for h in range(a.first,a.h+1):
            if a.resume and path(h).exists():validate(read(path(h)),h)
            else:search(h)
