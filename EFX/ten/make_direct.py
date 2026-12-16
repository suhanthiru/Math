"""Regenerate every small direct cycle refutation without a solver.

The verifier independently reconstructs all claims, deletion comparisons
and competitors. This script only provides proposed proof records.
"""
from pathlib import Path
from collections import Counter
import gzip,json,sys,argparse
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pure import N, items, gt, state, menu, normalize, arithmetic, leaf, all_cycles, cases, need

def word(y,mask):
    need(sum(a.bit_count() for a in y)==sum(y).bit_count(),'reused item')
    return ''.join(next((str(i) for i in N if y[i]&h),'4') for h in items[1023])+format(mask,'x')

def prove(code):
    x,facts=state(code,4,2)
    tags=list(map(int,code[6:].rstrip('x')))
    n=len(tags)
    f=512
    sets=[];lines=[];known=set()
    def add(q,rec):
        if q is not None and q not in known:
            known.add(q);sets.append(q);lines.append(rec)
    def A(*zs):
        q=normalize(zs)
        if q is not None:
            z=sorted(q)
            add(arithmetic(z,[1]*len(z)),['A',z])
    def M(y):
        w=word(y,sum(1<<i for i in N if y[i]!=x[i]))
        add(menu(x,2,w,0),['M',w,0])
    for q in sorted(facts,key=lambda q:sorted(q)):
        add(q,['F',sorted(q)])
    for b in x:
        # Passing an old deletion test implies passing any subtest.
        for i in N:
            v=b
            while v:
                for h in items[b-v]:
                    if x[i] not in (v,v+h): A(gt(i,x[i],v),gt(i,v+h,x[i]))
                v=(v-1)&b
    r=[sum(items[x[j]][:t]) if t else x[j] for j,t in enumerate(tags)]
    for i,t in enumerate(tags):
        if t:
            y=x.copy()
            y[i]=r[i]+f
            M(y)
    y=x.copy()
    for j,t in enumerate(tags):
        i=(j+n-1)%n
        q=x[i]-r[i]
        if t==1 and q.bit_count()==1:
            y[i]=q+r[j]
            # Old > claim at i, claim at j > old. Therefore
            # the new pair beats old in i's row.
            A(gt(i,x[i],r[j]+f),gt(i,r[i]+f,x[i]),gt(i,y[i],x[i]))
        else:
            y[i]=r[j]+(f if t else 0)
    M(y)
    # Find a unit contradiction and retain only the dependencies.
    false=set();prior=[]
    while True:
        before=len(false)
        for k,u in enumerate(sets):
            left=u-false
            if not left:
                used=[k]
                core=set(u)
                for l,p in prior[::-1]:
                    if l not in core:continue
                    core.remove(l)
                    core.update(sets[p]-{-l})
                    used.append(p)
                need(not core,'unexplained premise')
                ls=[lines[j] for j in reversed(used)]
                ls.append(['R',[],list(range(len(ls)))])
                d=dict(case=code,order=4,rule=2,lines=ls)
                return d,leaf(d)
            if len(left)==1:
                z=-next(iter(left))
                if z not in false:prior.append((z,k));false.add(z)
        need(len(false)>before,'propagation stalled on '+code)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--out',type=Path,default=HERE/'direct')
    opts=a.parse_args()
    opts.out.mkdir(parents=True,exist_ok=True)
    counts=Counter();total=Counter()
    for c in sorted(all_cycles-cases):
        data,stat=prove(c)
        labels=sum(t not in '0x' for t in c[6:])
        counts[min(2,labels)]+=1
        total.update(stat)
        raw=json.dumps(data,separators=(',',':')).encode()
        (opts.out/(c+'.json.gz')).write_bytes(gzip.compress(raw,6,mtime=0))
    print('Verified direct exchanges',dict(counts),'by zero, one or multiple labels',dict(total))
