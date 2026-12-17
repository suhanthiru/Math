"""Build all reduced exterior paired sets with exactly two rank-two factors."""
from splitline import *
from itertools import combinations
from splitfinal import highterm
from crosslift import pair,eliminator,solve
import os
@cache
def subgroups(v,s,maxk):
    ps=[(u,b) for u,w in enumerate(graph(s),1) for b in w]
    out=[]
    for k in range(maxk+1):
        for t in combinations(ps,len(s)+k):
            a=[xx(u,b)for u,b in t]
            if len(basis(a))<len(s):continue
            w=0
            if k:
                for i,x in enumerate(span(a)):
                    if x==0:w|=i
            h=rref(t[i][1]for i in bits(w))
            pts=tuple((xx_a(u,v)<<3,tr(b))for u,b in t)
            out.append((pts,h,k))
    return out
def xx_a(u,v):return (v if u&1 else 0)|(8*v if u&2 else 0)
@cache
def norms(hi):
    a,b=zip(*hi)
    small=sorted(1+(p<<4)+(q<<7)for p,q in permutations([1,2,3],2))
    pre=[(tuple(sorted(mul(mul(p,x),q)for x in a)),p,q)for p,q in product(small,GL)]
    ma=min(pre)[0]
    trans=[]
    for u,p,q in pre:
        if u==ma:
            l=[mul(mul(p,x),q)for x in a];m=[mul(inv[q],y)for y in b]
            for r in GL:
                w=tuple(sorted((x,mul(y,r)) for x,y in zip(l,m)))
                trans.append((w,p,q,r))
    mb=min(trans)[0]
    return [(tuple(mul(mul(p,x),q)for x in range(512)),tuple(mul(mul(inv[q],x),r)for x in range(512)))
            for t,p,q,r in trans if t==mb]
def normalize(hi,s):
    return min(tuple(sorted((x[a],y[b]) for a,b in s))for x,y in norms(hi))
def check(s):
    p,k=eliminator([pair(a,b)for a,b in s])
    assert len(p)==16
    h=len(basis(s[i][1] for i in range(len(s))if any(z>>i&1 for z in k)))
    assert h>=len(k)+2
    tar=[sum(pair(1<<(3*i+j),1<<(3*j+r))for j in range(3))if i else 0 for r in range(3)for i in range(3)]
    ys=[solve(p,z)for z in tar]
    assert None not in ys
    c=[sum((x>>j&1)<<i for i,x in enumerate(ys))for j in range(len(s))]
    return [0,len(s),h,*k,*(x for (a,b),v in zip(s,c)for x in(a,b,v))]
def generate_rows(cases,maxk):
    seen=set();stat=Counter()
    for d,e,z,w,l in cases:
        hi=tuple(highterm(*a)[:2]for a in setup(d,e,z,w))
        for q in product(*(subgroups(v,s,maxk)for v,s in l)):
            k=sum(p for _,_,p in q)
            if not 0<k<=maxk:continue
            h=len(basis(b for _,s,_ in q for b in s))
            if h<k+2:continue
            stat[k,h]+=1
            t=hi+sum((g for g,_,_ in q),())
            assert len(t)==16+k
            seen.add(normalize(hi,t))
    print('raw',sorted(stat.items()),flush=True)
    ans=sorted([check(s) for s in sorted(seen)])
    print('representatives',sorted(Counter(tuple(a[1:3])for a in ans).items()),flush=True)
    return ans
if __name__=='__main__':
    import sys
    d=Path(__file__).resolve().parent
    src=lists(json.loads((d/'splitwide.json').read_text(encoding='ascii')))
    a=generate_rows(src,int(sys.argv[1])if len(sys.argv)>1 else 6)
    for n in range(17,23):
        with (d/('widesub%d.txt'%n)).open('w',encoding='ascii',newline='\n')as fp:
            for row in a:
                if row[1]==n:print(*row,file=fp)

