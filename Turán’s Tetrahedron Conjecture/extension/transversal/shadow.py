"""Exact identities for an arbitrary pair cover. No cached data or external modules.
The local checks include repeated vertex slots through random weighted examples.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement as reps, product
from fractions import Fraction as F
from random import Random
def local():
    v=range(4)
    E=list(combinations(v,2))
    T=list(combinations(v,3))
    counts=Counter()
    for e in range(64):
        G={a for k,a in enumerate(E) if e>>k&1}
        Q={a for k,a in enumerate(T) if any(b in G for b in combinations(a,2))}
        for h in range(15):
            H={a for k,a in enumerate(T) if h>>k&1}
            if not H<=Q:continue
            counts[0]+=1
            for i in range(3):
                j,k=[z for z in range(3) if z!=i]
                a=int(tuple(sorted((i,j))) in G)
                b=int(tuple(sorted((i,k))) in G)
                c=int((j,k) in G)
                A=int(T[0] in H)
                assert a+b+c-A==a*b+c*(1-A)+(a+b-a*b)*c+(a+b-a*b)*(1-c)*(1-A)
            if not {(0,1),(2,3)}<=G:continue
            counts[1]+=1
            cross=len(G)-2
            tri=sum(all(b in G for b in combinations(a,2)) for a in T)
            assert 4*int(cross==0)>=4-4*cross+3*tri
            assert sum(a not in H for a in T)>=1
            if not cross:
                counts[2]+=1
                assert all(sum(b in G for b in combinations(a,2))==1 for a in T)
    print('local cases',sorted(counts.items()),flush=True)
def get(t):
    return tuple(sorted(t))
def graph(n,w,G,H):
    S=sum(w)
    V=range(n)
    def g(i,j):return int(get((i,j)) in G)
    def a(i,j,k):return int(get((i,j,k)) in H)
    d=[sum(w[j]*g(i,j) for j in V) for i in V]
    e=sum(x*y for x,y in zip(w,d))
    if not e:return
    U=sum(x*y*y for x,y in zip(w,d))
    A=sum(x*y**3 for x,y in zip(w,d))
    B=sum(w[i]*w[j]*g(i,j)*d[i]*d[j] for i,j in product(V,repeat=2))
    C=R=L=W=H0=R0=0
    for i,j,k in product(V,repeat=3):
        x=w[i]*w[j]*w[k]
        p,q,r,o=g(i,j),g(i,k),g(j,k),a(i,j,k)
        H0+=x*d[i]*(p+q+r-o)
        C+=x*d[i]*p*q*r
        R+=x*d[i]*r*(1-o)
        y=x*r*(1-p)*(1-q)*(1-o)
        R0+=y*d[i]
        L+=y
        W+=y*(d[j]+d[k])
    assert A>=B>=C>=0
    assert 4*R>=e*e
    assert 4*R0>=e*e-4*B+3*C
    assert H0>=A+B+(B-C)+R+W
    assert (A+B)*e>=2*U*U
    vmax=max(sum(w[k]*(1-a(i,j,k)) for k in V) for i,j in G)
    assert 2*(A+B+W)*e>=(2*U+L)**2-e*vmax*L
    # Shift a pair of weights, checking the first and second derivatives
    # in actual polynomials. The equality with the Hessian bound uses
    # loopless, distinct-slot data, as in the proof.
    if all(i!=j for i,j in G) and all(len(set(t))==3 for t in H):
        def Q(x):
            return S*2*sum(x[i]*x[j] for i,j in G)-2*sum(x[i]*x[j]*x[k] for i,j,k in H)
        for i,j in G:
            v=[int(k==i)-int(k==j) for k in V]
            y=[a+b for a,b in zip(w,v)]
            z=[a-b for a,b in zip(w,v)]
            assert Q(y)+Q(z)-2*Q(w)==-4*(S-sum(w[k]*a(i,j,k) for k in V))
def weighted():
    rng=Random(137816)
    count=0
    for repeat in (0,1):
        for n in range(2,9):
            seq=reps if repeat else combinations
            V=range(n)
            for _ in range(150):
                G={k for k in seq(V,2) if rng.randrange(3)==0}
                H={t for t in seq(V,3) if any(k in G for k in combinations(t,2)) and rng.randrange(4)!=0}
                for u in reps(V,4):
                    ts=tuple(combinations(u,3))
                    if all(t in H for t in ts):H.remove(rng.choice(ts))
                w=[rng.randrange(1,9) for v in V]
                graph(n,w,G,H)
                count+=1
    print('integer weighted tests',count)
def scalar():
    for lam,U,L,X in product((F(i,7) for i in range(5)),repeat=4):
        P=U+L/2
        assert 2*P*P-3*lam*U-F(3,4)*lam*L==2*(P-F(3,4)*lam)**2+F(3,4)*lam*L-F(9,8)*lam**2
        assert (U-F(3,2)*lam)*(3*lam-U)+F(9,8)*(U-2*lam)**2==U*U/8
        assert F(9,16)*lam*U+F(3,2)*lam*L+F(3,4)*X == F(9,16)*lam*P+F(13,8)*(F(3,4)*lam*L+X)-F(7,8)*X
        assert F(9,16)*lam*P+F(13,8)*(F(9,8)*lam**2-2*(P-F(3,4)*lam)**2)==F(7569,3328)*lam**2-F(13,4)*(P-F(87,104)*lam)**2
    assert F(19,64)+F(13,32)==F(45,64)
    assert F(45,64)/F(7569,3328)==F(2340,7569)>F(5,9)**2
    print('exact scalar identities, squared constant',F(2340,7569))
if __name__=='__main__':
    local()
    scalar()
    weighted()
