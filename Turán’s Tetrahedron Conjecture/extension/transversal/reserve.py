"""Exact check of the overlap argument on finite weighted graphs with loops.
Run python -I -B reserve.py. No optimization or external dependencies.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as tuples, combinations, product
from random import Random
rng=Random(23627211)

def scalar():
    p=Q(5,24)
    v=Q(11,20)
    assert v**2-Q(5,9)*v**3>p and p/8<Q(1,20)
    for x,b,k in [(Q(57,100),p/2,Q(1,20)),(Q(68,100),0,Q(1,10))]:
        c=v*v+Q(1,10);d=Q(5,9)*v**3+k
        f=Q(7,24)*x**3+b*x**2-c*x+d
        m=Q(7,8)*x*x+2*b*x-c
        print("tangent",x,"slope",m,"values",f+m*(Q(1,2)-x),f+m*(1-x))
        assert m>0 and f+m*(Q(1,2)-x)>0
    # Equality of all cubic coefficients from evaluation at four arguments.
    for s,t in product(range(4),repeat=2):
        assert Q(12,25)*s**3-s*t*t+Q(5,9)*t**3==(t-Q(6,5)*s)**2*(Q(5,9)*t+Q(1,3)*s)
        assert (s-t)**2+2*t*(s-t)+t*t==s*s
    for y in range(201):
        z=Q(y,200)
        if z>=Q(1,5):assert (1+z)**2<=8*z
        else: assert 2*(1-z)**2>=1+(1-z)*z

def subgraphs(n,G):
    D=[frozenset()]
    for j in range(n):
        if G[j,j]:
            D+= [s|{j} for s in D if all(G[i,j] for i in s)]
    return D

def stress(n,reps):
    I=range(n); pairs=list(tuples(I,2)); tried=nonzero=multiple=0
    for mask in range(reps or 1<<len(pairs)):
        G={}
        for r,(i,j) in enumerate(pairs):
            G[i,j]=G[j,i]=rng.randrange(2) if reps else (mask>>r)&1
        D=subgraphs(n,G)
        if reps:
            w=[rng.randrange(1,16) for i in I]
        else:w=[1+(i+mask)%3 for i in I]
        mass=lambda s:sum(w[i] for i in s)
        a=max(map(mass,D))
        for S in D:
            if mass(S)<a:continue
            tried+=1;B=set(I)-S
            T=[c for c in D if c and c<=B]
            N={c:frozenset(x for x in S if any(not G[x,y] for y in c)) for c in T}
            h={x:w[x] for x in S}
            H=lambda s:sum(h[x] for x in s)
            order=list(S)
            if reps:rng.shuffle(order)
            for x in order:
                h[x]-=min([h[x]]+[H(N[c])-mass(c) for c in T if x in N[c]])
            q=H(S)
            assert all(h[x]>=0 for x in S)
            assert all(a-mass(c)>=mass(S-c)-H(S-c) for c in D)
            tight=sorted([c for c in T if H(N[c])==mass(c)],key=mass,reverse=True)
            R=set();Y=set();parts=[];chosen=[]
            for c in tight:
                m=H(N[c]-R);u=mass(c)
                assert m<=mass(c-Y)
                r=m
                if m:
                    parts.append((m,u))
                    for y in c-Y:
                        k=min(r,w[y]);r-=k
                        if k:chosen.append((y,k,c))
                assert r==0
                R.update(N[c]);Y.update(c)
            assert H(R)==q==sum(m for m,u in parts)
            nonzero+=q>0;multiple+=len(parts)>1
            c={x:sum(w[y]*G[x,y] for y in B) for x in S}
            d={y:sum(w[z]*G[y,z] for z in B) for y in B}
            U=sum(w[x]*c[x]**2 for x in S)
            K=sum(w[x]*w[y]*w[z]*G[y,z]*int(bool(G[x,y] or G[x,z]))
                  for x,y,z in product(S,B,B))
            V=sum(w[y]*w[z]*G[y,z]*min(d[y],d[z]) for y,z in product(B,B))
            triangle=sum(w[x]*w[y]*w[z]*G[y,z]*G[x,z]*G[x,y] for x,y,z in product(B,repeat=3))
            F=sum(m*(q-u) for m,u in parts)
            P=sum(m*(q-u)**2 for m,u in parts)
            J=sum(m*(q-u)*u for m,u in parts)
            T0=sum(m*u*u for m,u in parts)
            assert sum(h[x]*c[x] for x in S)>=F and U*q>=F*F
            assert K>=J and V>=triangle>=T0
            assert 2*U>=P and 2*U+2*K+T0>=q**3
            if q:
                u=parts[0][0]
                assert parts[0][1]==u and U>=u*u*(q-u)
                assert 5*u**3+8*(q-u)*u*u<=5*q**3
                # Check projections of the nonsymmetric triangle measure.
                assert len(set(i for i,_,_ in chosen))==len(chosen)
                for x,y in product(B,repeat=2):
                    m0=sum(k*mass(C) for i,k,C in chosen if i==x and y in C)
                    m1=sum(k for i,k,C in chosen if x in C and y in C)
                    assert m0<=q*w[x]*G[x,y] and m1<=q*G[x,y]
    print(n,"colours, maximum cliques",tried,"positive reserves",nonzero,"multiple pieces",multiple)
    return tried

if __name__=="__main__":
    scalar()
    print("checked",sum(stress(n,0 if n<6 else 3000) for n in range(2,10)))
