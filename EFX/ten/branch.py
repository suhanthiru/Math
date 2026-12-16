"""Finite rank branching. A good never named so far can stand for all such goods.
Indexing keeps agent roles unchanged so that parent menus remain usable."""
from split import rows,key
from pathlib import Path
import json,argparse,itertools

def forks(code,i):
    p=rows(code);free=set('0123456789').difference(*p)
    gset=((set('0123456789')-free)-set(p[i]))|({min(free)} if free else set())
    return [','.join(p[:i]+(p[i]+g,)+p[i+1:]) for g in sorted(gset)]
def compact(seq):
    d={}
    for k in seq:d.setdefault(key(rows(k)),k)
    return sorted(d.values())
def descend(code,plan):
    seq=[code]
    for i in plan:seq=compact(c for k in seq for c in forks(k,int(i)))
    return seq
def remap(d,code):
    r=[list(map(int,s)) for s in rows(code)]
    if any(p[:len(t)]!=t for p,t in zip(r,d['prefix'])):raise ValueError((r,d['prefix']))
    return {'menu':d['menu'],'prefix':r}
def batches(codes,plan,path,parent):
    queue=[]
    for code in codes:
        tasks=descend(code,plan)
        if parent:
            for folder in parent.split(';'):
                src=Path(folder)/(code+'.trial')
                if not src.exists():continue
                d=json.loads(src.read_text())
                dest=path.with_suffix('')
                dest.mkdir(exist_ok=True)
                for k in tasks:(dest/(k+'.json')).write_text(json.dumps(remap(d,k)))
                break
        queue.extend(tasks);print(code,len(tasks))
    path.write_text('\n'.join(queue)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('codes',nargs='+')
    p.add_argument('--plan',default='1')
    p.add_argument('--dest',default=Path('branch.txt'),type=Path)
    p.add_argument('--parent')
    a=p.parse_args()
    batches(a.codes,a.plan,a.dest,a.parent)
