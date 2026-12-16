"""Independent rational contact-set audit for Appendix C.

Use orthogonal mode vectors in 4D. Compute all projections directly by
enumerating supporting lines, vertices and triangular faces. An accepted
candidate must have a convex representation AND pass the variational test.
No projection formula from the paper is used.
"""
from fractions import Fraction as Q
from random import Random
from itertools import combinations
from collections import Counter
from argparse import ArgumentParser
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))

def mul(t,x):
    return tuple(t*y for y in x)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def sq(a):
    return dot(a,a)

def support(S,x):
    return max(dot(a,x) for a in S)

def points(S,x):
    yield from S
    for a,b in combinations(S,2):
        v=sub(b,a)
        t=dot(sub(x,a),v)/sq(v)
        if 0<t<1:
            yield add(a,mul(t,v))
    for a,b,c in combinations(S,3):
        u,v=sub(b,a),sub(c,a)
        d=sq(u)*sq(v)-dot(u,v)**2
        if d:
            h,k=dot(sub(x,a),u),dot(sub(x,a),v)
            s=(sq(v)*h-dot(u,v)*k)/d
            t=(sq(u)*k-dot(u,v)*h)/d
            if s>0 and t>0 and s+t<1:
                yield add(a,add(mul(s,u),mul(t,v)))

def proj(S,x):
    S=list(dict.fromkeys(S))
    for y in points(S,x):
        v=sub(x,y)
        if dot(y,v)==support(S,v):
            return y
    raise AssertionError("No projection")

def slack(a,b):
    x,f,u=a
    y,g,v=b
    return 2*(f-g-dot(v,sub(x,y)))-sq(sub(u,v))

zero=(Q(0),)*4
counts=Counter()

def test(n,h,k,first,second,rng):
    # The pair (v,w) is orthogonal and is not aligned with the coordinate axes.
    d,w=mul(first,(1,2,-2,3)),mul(second,(-1,0,1,1))
    assert dot(d,w)==0
    p,r=1-k*h,h-1
    def a(j):
        if d==zero:
            return Q(1)
        assert p>0
        return 1+h*sum(p**(-i) for i in range(1,j+1))
    if d!=zero:
        assert a(n)*abs(r)**n<=1
    if w!=zero:
        assert r>0 and (p<=0 or r**n*(1+h*sum(p**(-i) for i in range(1,n+1)))>=1)
    K=[zero,sub(d,mul(r,w)),add(d,w)]
    Y=[zero,mul(a(n)-1,d)]
    T=[add(z,y) for z in K for y in Y]
    data=[(zero,Q(0),zero)]
    for i in range(n+1):
        osc=mul((-r)**i,w)
        x=add(mul(a(n-i),d),osc)
        u=add(d,osc)
        y=sub(x,u)
        g=dot(d,y)+sq(u)/2
        if i:
            x0,_,u0=data[-1]
            assert x==sub(x0,mul(h,add(mul(k,x0),mul(1-k,u0))))
        data.append((x,g,u))
    assert all(slack(a,b)>=0 for a in data for b in data)
    xs=[z for z,_,_ in data]+T
    for _ in range(18):
        m=[rng.randrange(1,21) for _ in T]
        a0=zero
        for c,t in zip(m,T,strict=True):
            a0=add(a0,mul(Q(c,sum(m)),t))
        xs.append(a0)
        xs.append(add(a0,mul(Q(1,2**44),(1,1,1,1))))
    for _ in range(50):
        xs.append(tuple(Q(rng.randrange(-47,48),rng.randrange(1,13)) for _ in zero))
    for x in xs:
        z=proj(K,x)
        y=proj(Y,sub(x,d))
        # Project onto the hull of the vertex sums independently.
        c=proj(T,x)
        dist2=sq(sub(x,c))
        a0,b0=dot(z,x)-sq(z)/2,dot(d,y)+sq(sub(x,y))/2
        u0,u1=z,sub(x,y)
        assert 2*(b0-a0)==dist2==sq(sub(u0,u1))
        assert 2*dot(d,y)==2*dot(z,y)
        assert add(z,y)==c
        fixed=[(t,u) for xi,t,u in data if xi==x]
        if fixed:
            assert all(t==a0==b0 and u==u0==u1 for t,u in fixed)
        counts["queries"]+=1
        counts["on_set" if not dist2 else "off_set"]+=1
        grad_c=proj(K,c)
        for alpha in (Q(0),Q(1,3),Q(1)):
            u=add(mul(1-alpha,u0),mul(alpha,u1))
            val=(1-alpha)*a0+alpha*b0
            bot=sq(u)/2+support(K,sub(x,u))
            top=dot(u,x)-sq(u)/2-support(Y,sub(u,d))
            assert bot<=val<=top
            assert sq(sub(u,grad_c))<=dot(sub(u,grad_c),sub(x,c))
            for t in set([bot,top,val]):
                counts["extensions"]+=1
                assert all(slack((x,t,u),b)>=0 and slack(b,(x,t,u))>=0 for b in data)
                # Test the actual affine-piece construction at each prescribed prox point.
                for xi,ti,ui in data+[(x,t,u)]:
                    v=sub(xi,ui)
                    plane=t-sq(u)/2+dot(u,sub(v,sub(x,u)))
                    assert max(plane,support(K,v))==ti-sq(ui)/2
                    if xi==x:
                        assert plane>=support(K,v)
                    else:
                        assert dot(ui,v)==support(K,v)>=plane
    counts["runs"]+=1

def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    rng=Random(19017)
    for n,h,k in [(1,Q(4,3),Q(1,4)),(2,Q(4,3),Q(3,8)),(2,Q(3,2),Q(0))]:
        for a,b in [(1,0),(0,1),(2,3)]:
            test(n,h,k,Q(a,9),Q(b,11),rng)
    for n,h,k,a,b in [(4,Q(1,2),Q(0),1,0),(7,Q(1),Q(3,4),1,0),
                      (3,Q(3,2),Q(2,3),0,1),(5,Q(19,10),Q(9,10),0,1)]:
        test(n,h,k,Q(a,13),Q(b,8),rng)
    print(counts)
    if args.out:
        args.out.write_text(json.dumps(dict(counts),sort_keys=True,indent=2)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
