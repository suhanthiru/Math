"""Independent affine rank-two enumeration for class 482 (and similar lines).

This program uses four-dimensional probes and kernels, not a Gray walk.
The matrix-unit target and rank-one tests use row masks, with C in trace order.
"""
from geo import *
from upper import target,pair,verify
from hashlib import sha256
import sys,struct
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from catalogue import collisions,residual

def rank_at_most_two(m):
    u=v=0
    while m:
        r=m&511;m>>=9
        if not r:continue
        if not u:u=r
        elif r==u:continue
        elif not v:v=r
        elif r not in (v,u^v):return False
    return True
def rankone(m):
    if not m:return None
    c=0;b=0
    for j in range(9):
        r=m>>(9*j)&511
        if not r:continue
        if c and r!=c:return None
        c=r
        b|=1<<j
    assert pair(b,c)==m
    return b,c
def splits(m):
    rb=basis((m>>(9*j))&511 for j in range(9))
    assert len(rb)==2
    c,d=rb
    # For any two independent right factors the left vectors are unique.
    out=[]
    for x,y in [(c,d),(c,c^d),(d,c^d)]:
        a=b=0
        for i in range(9):
            r=(m>>(9*i))&511
            if r in (x,x^y):a|=1<<i
            if r in (y,x^y):b|=1<<i
        assert a and b and a!=b and pair(a,x)^pair(b,y)==m
        out.append(((a,x),(b,y)))
    return out

def evaluate(m,x):
    return sum(dot(m>>(9*j),x)<<j for j in range(9))
def coordinates(ps,mask):
    res=0
    for j in bits(mask):res^=ps[j]
    return res
def eliminator(columns):
    piv={};free=[]
    for j,v in enumerate(columns):
        y=1<<j
        while v:
            p=v.bit_length()-1
            if p not in piv:
                piv[p]=v,y
                break
            vx,yx=piv[p]
            v^=vx;y^=yx
        if not v:free.append(y)
    return piv,free
def solve(piv,v):
    y=0
    while v:
        p=v.bit_length()-1
        if p not in piv:return None
        a,b=piv[p];v^=a;y^=b
    return y
class Probe:
    def __init__(self,ps):
        self.ps=ps
        # Any 4-dimensional probe works by rank-nullity.
        b=basis([345,191,234,19])
        assert len(b)==4
        points=span(b)[1:]
        self.points=points
        self.tests=[]
        vals={x:[evaluate(m,x)for m in ps] for x in points}
        for u in points:
            for v in points:
                if not u<v<u^v:continue
                eq=[x|(y<<9)for x,y in zip(vals[u],vals[v])]
                piv,free=eliminator(eq)
                self.tests.append((u,v,piv,free))
        assert len(self.tests)==35
        self.cache={}
    def fiber(self,m):
        if m in self.cache:return self.cache[m]
        e={p:evaluate(m,p) for p in self.points}
        out={}
        for u,v,piv,free in self.tests:
            x=solve(piv,e[u]|e[v]<<9)
            if x is None:continue
            a=m^coordinates(self.ps,x)
            prev=0
            for i in range(1<<len(free)):
                if i:
                    j=(i&-i).bit_length()-1
                    x^=free[j];a^=coordinates(self.ps,free[j])
                if rank_at_most_two(a):
                    assert rankone(a) is None and a!=0
                    out[x]=a
        self.cache[m]=out
        return out
def aff(s,f):
    t=target(f)
    for a,b,c in s:
        if dot(a,f):t^=pair(b,c)
    return t
def dual(x,y):return next(a for a in range(1,512)if dot(a,x) and not dot(a,y))
def lifts(s,line,stat):
    assert len(verify(s,line))==19
    ps=[pair(b,c)for a,b,c in s]
    assert len(basis(ps))==19
    el=Probe(ps)
    for p,q in zip(line,line[1:]+line[:1]):
        f=dual(q,p);g=dual(p,q)
        m=aff(s,f);n=aff(s,g)
        for mask,u in el.fiber(m).items():
            stat['first']+=1
            for (b,c),(d,e) in splits(u):
                for i,j in product([0,1],repeat=2):
                    for mix,w in el.fiber(n^(i*pair(b,c))^(j*pair(d,e))).items():
                        stat['second']+=1
                        h=[(a^((mix>>k&1)*p)^((mask>>k&1)*q),v,z) for k,(a,v,z) in enumerate(s)]
                        h.extend([(q^(i*p),b,c),(q^(j*p),d,e)])
                        for (b1,c1),(d1,e1) in splits(w):
                            yield h+[(p,b1,c1),(p,d1,e1)]
def check(path='projected482.txt',line=(1,84,85)):
    line=list(line)
    assert len(line)==3 and line[0]^line[1]==line[2]
    stat=Counter();unique=set()
    for data in Path(path).read_text().splitlines():
        v=list(map(int,data.split()))
        assert len(v)==57
        s=list(zip(v[::3],v[1::3],v[2::3]))
        stat['profiles']+=1
        for t in lifts(s,line,stat):
            # Convert C only for the separate output-convention checker.
            out=[(a,b,tr(c))for a,b,c in t]
            assert not residual(out)
            for h in zip(*t):assert max(Counter(h).values())<=2
            w=list(collisions(out))
            if w:
                print('binary W',w,'scheme',out);raise ValueError('test all lifts')
            stat['lifts']+=1
            unique.add(struct.pack('<69H',*(x for term in sorted(t)for x in term)))
    print(dict(stat),'distinct ordered-coordinate sums up to product permutation',len(unique),flush=True)
    print('sorted list SHA256',sha256(b''.join(sorted(unique))).hexdigest())
    return stat
if __name__=='__main__':
    if len(sys.argv)==1:
        assert check()==Counter(profiles=162,first=480,second=404,lifts=1212)
    else:
        a,b=map(int,sys.argv[2:4])
        check(sys.argv[1],[a,b,a^b])

