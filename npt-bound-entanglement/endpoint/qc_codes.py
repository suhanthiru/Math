"""Exact compressed tests from lists of product dyads. All energies multiplied by 2^n."""
from collections import defaultdict,Counter
from itertools import product,combinations_with_replacement
from fractions import Fraction as Fr

def cat_tags(n):
    assert n>0 and n&(n-1)==0
    for i in range(n):
        for t in (0,1):
            yield i,t,[(i&j).bit_count()%2^t for j in range(n)]

def build(tags,swap=False):
    u=[[],[]];v=[[],[]]
    for i,t,h in tags:
        for a in range(2):
            x=h[:];y=[1-s for s in x]
            x[i]=y[i]=[t,2][a^(t if swap else 0)]
            u[a].append(tuple(x));v[a].append(tuple(y))
    return u,v

def dyads(u,v):
    return Counter((x,y) for A,B in zip(u,v) for x in A for y in B)

def patterns(C):
    groups=defaultdict(list)
    for (a,b),c in C.items():
        key=bytes(0 if x==y else 3*x+y+1 for x,y in zip(a,b))
        groups[key].append((bytes(a),bytes(b),c))
    return groups

def energy(C):
    z=0
    for key,g in patterns(C).items():
        k=[i for i,x in enumerate(key) if not x]
        for x,y,c in g:
            for a,b,d in g:
                z+=c*d*(-1)**sum(x[i]!=a[i] for i in k)*2**(len(key)-len(k))
    return z

def slice_Q(C,i):
    groups=defaultdict(list)
    for key,g in patterns(C).items():
        groups[key[:i]+key[i+1:]].extend(g)
    Q=[[0]*9 for _ in range(9)]
    for key,g in groups.items():
        k=[j+(j>=i) for j,x in enumerate(key) if not x]
        m=2**(len(key)-len(k))
        for x,y,c in g:
            r=3*x[i]+y[i]
            for a,b,d in g:
                Q[r][3*a[i]+b[i]]+=c*d*(-1)**sum(x[j]!=a[j] for j in k)*m
    return Q

def delta(Q):
    # Delta(w) = 2 row + 2 col - q(Xw) - 2 Re b(T,Xw)  in units of 2^{-n}
    # Collect holomorphic/antiholomorphic quadratic in normalized w.
    pairs=list(combinations_with_replacement(range(3),2))
    D=[[0]*6 for _ in range(6)]
    def add(a,b,c,d,r):
        D[pairs.index(tuple(sorted((a,b))))][pairs.index(tuple(sorted((c,d))))]+=r
    for i,j,k,l in product(range(3),repeat=4):
        v=Q[3*i+j][3*k+l]
        if v==0:continue
        add(i,l,j,k,-v)
        for t in range(3):
            if j==l:add(i,t,k,t,2*v)
            if i==k:add(l,t,j,t,2*v)
            if i==j:add(l,t,k,t,-v)
            if k==l:add(i,t,j,t,-v)
    assert D==[list(t) for t in zip(*D)]
    return D
def q(Q):
    return 2*sum(Q[i][i] for i in range(9))-sum(Q[i][j] for i,j in product([0,4,8],repeat=2))

def test(n,swap=False,sites=None,display=False):
    u,v=build(cat_tags(n),swap)
    C=dyads(u,v)
    z=energy(C)
    print('n',n,'swap',swap,'terms',len(C),'q',Fr(z,2**n),float(Fr(z,2**n)),flush=True)
    out=[]
    for i in (range(n) if sites is None else sites):
        Q=slice_Q(C,i)
        assert q(Q)==z
        D=delta(Q)
        if display:
            print(i,'max rows',max(D[j][j]+sum(abs(D[j][k]) for k in range(6) if j!=k) for j in range(6)))
            for r in D:print(r)
        out.append(D)
    return out
if __name__=='__main__':
    for n in [4,8,16,32,64]:
        for s in [False,True]:test(n,s,range(2),True)
