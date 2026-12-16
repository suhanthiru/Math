"""Independent finite checks of ordered equality links and the split loss.
The argument for arbitrary class sizes is in the accompanying text.
"""
from itertools import product, combinations_with_replacement as mult,permutations
from fractions import Fraction as R
from functools import cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cross
if not __debug__:raise RuntimeError("Assertions required")
I=range(3)
T=tuple(range(9))
S=tuple(product(I,(1,2)))
def meta(u):
    if isinstance(u,int):return u//3,2*(u%3),1
    i,a=u
    return (i+2)%3,2*a-1,-1
@cache
def arrow(v,w):
    i,a,r=meta(v);j,b,s=meta(w)
    return (i+(r if a<b else s))%3==j
@cache
def edge(v,w,u):
    for a,b,c in permutations((v,w,u)):
        if arrow(a,b) and arrow(a,c):return 0
        if not (arrow(a,b) or arrow(a,c) or arrow(b,a) or arrow(c,a)):return 0
    return 1
@cache
def link(v,a,b):
    i,x=v
    j,t=divmod(a,3)
    k,u=divmod(b,3)
    def h(j,t):return (t<x,t>=x,True)[(j-i)%3]
    if j==k:return int(not (h(j,t) and h(k,u)))
    if (k+1)%3==j:return link(v,b,a)
    return int((t<x and u<x,t>=x,True)[(j-i)%3])
def opts(v,w):return cross.N(v[0],v[1],w[0],w[1])
def pair(v,w):
    shared=[(a,b) for a,b in mult(T,2) if link(v,a,b) and link(w,a,b)]
    def possible(mask):
        return not any((mask>>a)&(mask>>b)&1 for a,b in shared)
    allowed=[m for m in range(512) if possible(m)]
    top=max(m.bit_count() for m in allowed)
    assert top+sum(a==b for a,b in shared)==6
    assert {m for m in allowed if m.bit_count()==top}==set(opts(v,w))
    assert sum(edge(v,w,a)<<a for a in T)==opts(v,w)[0]
def verify():
    for q in mult(T+S,4):
        assert sum(edge(*q[:i],*q[i+1:]) for i in range(4))<4
    for v in S:
        for a,b in product(T,repeat=2):
            assert link(v,a,b)==edge(v,a,b)
    for v,w in product(S,repeat=2):pair(v,w)
    for v,w,u in product(S,repeat=3):
        assert edge(v,w,u)==int(len({v[0],w[0],u[0]})==3 or any(a[0]==b[0] and (a[0]-c[0])%3==1 for a,b,c in permutations((v,w,u))))
    count=0
    for v,w,u in product(S,repeat=3):
        if v[0]!=w[0]:continue
        for i,j,k in product(*[range(len(opts(a,b))) for a,b in [(v,w),(w,u),(u,v)]]):
            n=opts(v,w)[i]&opts(w,u)[j]&opts(u,v)[k]
            if (u[0]-v[0])%3==1 or (u[0]-v[0])%3==2 and i:assert n
            if u[0]==v[0]:
                if i+j+k==0:assert n
                if u==v and v[1]<w[1] and i and j and not k:assert n
            count+=1
    print('Layer quadruples',len(list(mult(T+S,4))),'ordered pairs',len(S)**2,'local loss checks',count)

def terms(vectors,func):
    return sum(func(*p)*a*b*c for p in product(*vectors) for a,b,c in [tuple(v[i] for v,i in zip(vectors,p))])
def numeric(params,z,lam):
    s={v:params[v[1]-1]/3 for v in S}
    z={a:z[a]/3 for a in T}
    assert sum(s.values())==sum(z.values())==1
    Z=lambda i,a:3*sum(z[3*(i%3)+k] for k in range(a))
    D={v:Z(*v)-Z(v[0]+1,v[1]) for v in S}
    B=R(5,9)
    dszz=B-terms((s,z,z),edge)
    assert 27*dszz==3*sum(s[v]*D[v]**2 for v in S)
    assert terms((s,s,z),edge)==B
    assert terms((s,s,s),edge)==terms((z,z,z),edge)==B
    # Every combination of the 9 binary same-phase pair choices.
    Qs=tuple((v,w) for v,w in mult(S,2) if v[0]==w[0])
    for bits in product(range(2),repeat=9):
        q=dict(zip(Qs,bits))
        bit=lambda v,w:q.get(tuple(sorted((v,w))),0)
        pair=lambda v,w:opts(v,w)[bit(v,w)]
        d={v:3*sum(s[w]*bit(v,w)*(R(1) if v[1]>w[1] else R(1,2) if v[1]==w[1] else 0) for w in S) for v in S}
        dssz=B-terms((s,s,z),lambda v,w,u:(pair(v,w)>>u)&1)
        dsss=B-terms((s,s,s),lambda v,w,u:int(not pair(v,w)&pair(w,u)&pair(u,v)))
        assert 27*dssz==6*sum(s[v]*d[v]*D[v] for v in S)
        assert 27*dsss>=9*sum(s[v]*d[v]**2 for v in S)
        density_gap=3*lam*(1-lam)**2*dszz+3*lam**2*(1-lam)*dssz+lam**3*dsss
        slack=27*density_gap-9*lam*sum(s[v]*((1-lam)*D[v]+lam*d[v])**2 for v in S)
        assert slack>=0 and (slack>0)==any(bits)
    print('Exact rational identities, pair assignments',2**len(Qs),'split fraction',lam)
if __name__=='__main__':
    verify()
    numeric((R(1,3),R(2,3)),[R(j,7) for j in (2,2,3,1,4,2,5,1,1)],R(4,7))
    numeric((R(3,5),R(2,5)),[R(1,3)]*9,R(9,10))
