"""Independent checks on the paired-space frontier for a four-term row line.

Reads only the reduced paired spaces, constructs a direct binary slice matrix
instead of decomposing the tensor by split coordinates, and scans the
relations by subsets instead of eliminating a local ordered list.
"""
import json,sys
from itertools import product
from pathlib import Path
from functools import cache
from collections import Counter

def entries(n):
    return [i for i in range(n.bit_length())if n>>i&1]
def tensor(x,y):
    return sum(y<<(9*i)for i in entries(x))
def column(x,z):
    return sum(z<<(3*j)for j in entries(x))
def tr(x):
    return sum(1<<(3*(i%3)+i//3)for i in entries(x))
def space(s):
    r=[0]
    for x in s:r+=[p^x for p in r]
    return r
def gauss(s):
    # Echelon with the lowest one as pivot
    m={}
    for x in s:
        while x:
            a=x&-x
            if a not in m:m[a]=x;break
            x^=m[a]
    return m
def inside(m,v):
    while v:
        a=v&-v
        if a not in m:return False
        v^=m[a]
    return True
def head(d,e,z,w):
    a1=2|4<<3
    a2=(z&1)|((z&2)<<2)|((w&1)<<2)|((w&2)<<4)
    b1=(d<<4)|32|128
    b2=e|4|64
    return ((a1,b1),(a2,b2))
def target():
    return [sum((1<<(3*j+k))<<(9*(3*i+j))for j in range(3))for k in range(3) for i in range(2)]
def label(u,v):
    return ((v if u&1 else 0)|(v<<3 if u&2 else 0))
@cache
def make(v,s):
    # All choices of at most one second factor per label (u,v,lambda).
    opts=[[]for i in range(3)]
    for x in space(s)[1:]:
        a,b=x&511,x>>9
        if b==0:opts[0].append(tr(a))
        if a==0:opts[1].append(tr(b))
        if a==b:opts[2].append(tr(a))
    tags=[(i,lam)for i in range(1,4)for lam in (0,1)]
    out={}
    for g in product(*[tuple([0]+opts[i-1])for i,lam in tags]):
        pts=tuple((label(u,v),b,lam)for (u,lam),b in zip(tags,g)if b)
        if not len(s)<=len(pts)<=len(s)+3:continue
        p=space([tensor(a,b)for a,b,lam in pts])
        rel=[i for i,x in enumerate(p)if not x]
        if len(rel)!=(1<<(len(pts)-len(s))):continue
        m=space([b*lam for a,b,lam in pts])
        k=tuple(sorted(m[i]for i in rel))
        if len(set(k))!=len(rel):continue
        q=0
        for x in rel:q|=x
        h=tuple(sorted(set(space([pts[i][1]for i in entries(q)]))))
        out.setdefault((k,h),[]).append(tuple(tensor(2*a+lam,b)for a,b,lam in pts))
    return out
def main(cases):
    hist=Counter();alltar=target();living=set()
    for idx,(d,e,z,w,grps)in enumerate(cases):
        hi=head(d,e,z,w)
        low=[];lowlabels=[]
        for v,s in grps:
            g=make(v,tuple(s));lowlabels.append(g)
            for x in s:
                p,q=x&511,x>>9
                low.append(tensor(v,tr(p))^tensor(v<<3,tr(q)))
        m=gauss([tensor(a,b)for a,b in hi]+low)
        assert len(m)==16 and all(inside(m,y)for y in alltar)
        for t in range(1,8):
            u=set(column(t,p)for p in range(8))
            possible=[[p for p in g if u.issuperset(p[0])]for g in lowlabels]
            for p in product(*possible):
                r=sum(len(k).bit_length()-1 for k,h in p)
                if r not in (2,3):continue
                if len(gauss(x for k,h in p for x in k))!=r:continue
                H=gauss(x for k,h in p for x in h)
                hist['r%d_h%d'%(r,len(H))]+=1
                if len(H)<r+2:continue
                assert len(H)==r+2
                living.add((idx,t));hist['choices']+=1
                leaf=(column(t,1),column(t,2),column(t,4))
                top=[(tensor(a*2,b),tensor(a*2+1,b))for a,b in hi]
                for s in product(*(g[key]for g,key in zip(lowlabels,p))):
                    q=sum(s,())
                    assert len(q)==14+r
                    for f in product(*top):
                        hist['tested%d'%r]+=1
                        m=gauss(q+f+leaf)
                        assert len(m)==19
                        if not all(inside(m,y<<9) for y in alltar):continue
                        hist['passed%d'%r]+=1
                        assert r==2
                        # If some output two-space made the maps H -> 3x2
                        # injective, with annihilator b, H could contain
                        # no rank-one nonzero element of the form ab^T.
                        for b in range(1,8):
                            assert any(inside(H,column(a,b))for a in range(1,8))
                            hist['blocked_planes']+=1
    hist['signatures']=len(living)
    print(dict(hist),flush=True)
    return dict(hist)
if __name__=='__main__':
    assert __debug__
    d=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().parent/'splitsets.json'
    main(json.loads(d.read_text(encoding='ascii')))

