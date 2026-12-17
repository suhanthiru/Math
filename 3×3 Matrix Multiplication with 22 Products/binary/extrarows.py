"""Exterior sets with extra rank-two points in split paired spaces."""
from splitextra import *
from split16 import generate
from splitfinal import write
from collections import Counter
def extra(cases):
    hist=Counter();raw=Counter();wanted=Counter()
    seen=set()
    for case in cases:
        low,high=points(case);hist[len(low),len(high)]+=1
        if len(high)==2:continue
        hi,p=space_sig(*case)
        pts=low+high
        ps=[pair(*a)for a in pts]
        _,rel=eliminator(ps);assert len(rel)==len(pts)-16
        masks=span(rel)
        for j in range(3,len(high)+1):
            for h in combinations(range(len(low),len(pts)),j):
                extra=min(23-j,len(low))
                for a in range(17-j,extra+1):
                    n=a+j
                    for ys in combinations(range(len(low)),a):
                        ids=ys+h;m=sum(1<<i for i in ids)
                        k=tot=0
                        for mask in masks:
                            if mask&m==mask:
                                k+=1;tot|=mask
                        if k!=1<<(n-16):continue
                        b=len(basis(pts[i][1]for i in bits(tot)))
                        raw[n,b]+=1
                        if b<n-14:continue
                        wanted[n,b]+=1
                        t=tuple(pts[i]for i in ids)
                        seen.add(normalize(hi,t))
    print('extra spaces',dict(sorted(hist.items())),flush=True)
    print('raw',sorted(raw.items()),flush=True)
    print('pass',sorted(wanted.items()),flush=True)
    rows=sorted(check(x)for x in seen)
    print('unique',sorted(Counter(tuple(a[1:3])for a in rows).items()),flush=True)
    return rows
if __name__=='__main__':
    d=Path(__file__).resolve().parent
    v=lists(json.loads((d/'splitwide.json').read_text(encoding='ascii')))
    s=extra(v)
    for n in range(17,24):
        write(d/f'extrasub{n}.txt',[a for a in s if a[1]==n])

