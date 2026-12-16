"""Exact finite stress tests of the two-path hitting bound. Use Python 3.11+.
The proof itself is analytic. The tests intentionally use unequal and zero weights.
"""
from itertools import product, combinations, permutations
from fractions import Fraction as Q
from random import Random
from math import prod
if not __debug__:raise RuntimeError('Assertions required')
def fourcycles(rows,cols,E):
    result=[]
    for (i,k),(j,l) in product(combinations(rows,2),combinations(cols,2)):
        for a,b in ((j,l),(l,j)):
            u=(i,a,k,b)
            if all((u[s],u[s-3]) in E for s in range(4)):
                result.append(u)
    return result
def paths(c):
    s=c+c
    return [tuple(s[i:i+3]) for i in range(4)]
def hits(cycles):
    # Keep every inclusion minimal cover, not only minimum cardinality.
    covers={frozenset()}
    for c in cycles:
        ways=paths(c)
        cand={h|{p} for p in ways for h in covers}
        covers={u for u in cand if not any(v<u for v in cand)}
    return covers
def verify(E,A,B,cycles,covers,w,d,stats):
    V=A+B
    if sum(w)<2*d:return
    r=[sum(w[j] for j in V if (i,j) in E) for i in V]
    l=[max(d-v,0) for v in r]
    e=[max(v-d,0) for v in r]
    H=[sum(w[j]*l[j] for j in V if (j,i) in E) for i in V]
    L=sum(x*y for x,y in zip(w,l))
    R=sum(x*y*y for x,y in zip(w,l))
    lower=[];upper=[]
    for side,opp in ((A,B),(B,A)):
        normalizers=[max(d,*(r[i] for i in c if i in side)) for c in cycles]
        C=sum(Q(prod(w[i] for i in c),t) for c,t in zip(cycles,normalizers))
        T=0
        def m(i,k):return sum(w[j] for j in opp if (i,j) in E and (j,k) in E)
        for i,k in product(side,repeat=2):
            u,v=m(i,k),m(k,i)
            assert u-v==r[i]-r[k]
            z=max(d,r[i],r[k])
            assert d*u*v>=z*(l[i]*u+l[k]*v-l[i]*l[k])
            T+=Q(w[i]*w[k]*u*v,z)
        assert T==2*C
        a=sum(w[i]*l[i] for i in side)
        gross=2*sum(w[i]*l[i]*w[j]*r[j] for i,j in E if i in side)-a*a
        assert 2*d*C>=gross
        lower.append(gross-2*sum(w[i]*e[i]*H[i] for i in opp))
        upper.append(C)
    assert sum(lower)==2*d*d*L-2*d*R-L**2
    for hit in covers:
        assert all(set(paths(c))&hit for c in cycles)
        M=sum(prod(w[i] for i in p) for p in hit)
        Mv=[sum(prod(w[j] for j in p if j!=i) for p in hit if i in p) for i in V]
        assert 3*M==sum(w[i]*Mv[i] for i in V)
        assert sum(w[i]*(l[i]**2-2*H[i]+2*Mv[i]) for i in V)==3*(R+2*M)-2*d*L
        assert 9*(R+2*M)>=4*d**3
        for C,opp in zip(upper,(B,A)):
            assert d*C<=d*M+sum(w[i]*e[i]*Mv[i] for i in opp)
        stats[0]+=1;stats[1]+=bool(cycles)
        stats[2]+=any(e[i]*w[i]*Mv[i] for i in V)
def run(a,b,samples=5):
    A=tuple(range(a));B=tuple(range(a,a+b))
    rng=Random(17099)
    count=0;stats=[0]*3
    for masks in product(range(2),repeat=a*b):
        E={(i,j) if z else (j,i) for z,(i,j) in zip(masks,product(A,B))}
        cycles=fourcycles(A,B,E)
        covers=hits(cycles)
        count+=len(covers)
        for j in range(samples):
            w=[rng.randrange(0,12) for i in range(a+b)] if j else [1]*(a+b)
            d=max(1,sum(w)//(2+j%4))
            verify(E,A,B,cycles,covers,w,d,stats)
    print(a,b,'orientations',2**(a*b),'minimal covers',count,'checks, cyclic, overload',*stats,flush=True)
def scalar():
    for z in range(1,15):
        for w in product(range(6),repeat=4):
            if sum(w)!=z:continue
            a,b,*rest=sorted(w,reverse=True)
            signed=2*z**3+9*sum(x*x*(x-z) for x in w)
            if 3*(a+b)<=2*z:
                assert signed>=0
                assert (signed==0)==(len([x for x in w if x])==3 and 3*a==z)
            else:
                t=3*(a+b)-2*z
                assert 4*signed>=-t**3
    print('scalar tests OK')
if __name__=='__main__':
    scalar()
    run(2,3,11)
    run(3,3,7)
