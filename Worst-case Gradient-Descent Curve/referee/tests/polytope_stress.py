"""Stress the theorem on a different family of nonseparable exact objectives.

The base examples are envelopes of support functions of weighted simplices
and half squared distances to other weighted simplices. Their gradients
are a projection or its residual. Independent Householder reflections mix
the coordinates. The interpolating functions are given globally.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
from random import Random
from gmpy2 import mpq as Q

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Q(0))


def axpy(a,s,b):
    return tuple(x+s*y for x,y in zip(a,b,strict=True))


def scale(s,a):
    return tuple(s*x for x in a)


def sq(x):
    return dot(x,x)


def reflection(x,a):
    return axpy(x,-2*dot(x,a)/sq(a),a)


def project(x,w,b):
    """Projection onto {v>=0, <w,v><=b}; check KKT, including inactive bound."""
    assert all(t>0 for t in w) and b>0
    keep=[i for i,y in enumerate(x) if y>0]
    lam=Q(0)
    while keep:
        t=sum(x[i]*w[i] for i in keep)-b
        if t<=0:
            break
        lam=t/sum(w[i]**2 for i in keep)
        new=[i for i in keep if x[i]>lam*w[i]]
        if len(new)==len(keep):
            break
        keep=new
    p=tuple(max(Q(0),v-lam*u) for v,u in zip(x,w,strict=True))
    assert lam>=0 and dot(w,p)<=b and lam*(dot(w,p)-b)==0
    assert all(v>=0 and v*(v+lam*u-z)==0 and v+lam*u>=z
               for v,u,z in zip(p,w,x,strict=True))
    return p,(tuple(keep),bool(lam))


def family(d,seed):
    rng=Random(seed)
    parts=[]
    for i in range(4):
        a=tuple(Q(rng.choice([-3,-2,-1,1,2,3])) for j in range(d))
        w=tuple(Q(rng.randint(1,7)) for j in range(d))
        cap=Q(rng.randint(2,13)*d,4)
        parts.append((a,w,cap))
    x=tuple(Q(rng.randint(-8,8),3) for j in range(d))
    if not sq(x):
        x=parts[0][0]
    def evaluate(y,k):
        f=k*sq(y)/2
        g=scale(k,y)
        active=[]
        for i,(a,w,cap) in enumerate(parts):
            u=reflection(y,a)
            p,sig=project(u,w,cap)
            active.append(sig)
            if i%2==0:
                e=p
                z=dot(u,p)-sq(p)/2
            else:
                e=axpy(u,-1,p)
                z=sq(e)/2
            weight=(1-k)*Q(i+1,10)
            f+=weight*z
            g=axpy(g,weight,reflection(e,a))
        return f,g,tuple(active)
    return x,evaluate


def pvalue(n,h,k):
    p=1-k*h
    z=p**n
    den=z+h*sum(p**i for i in range(n))
    assert den>=1
    f=z/den
    if n==0:
        assert f==1
    elif k==0:
        assert f==1/(1+n*h)
    elif not p:
        assert f==0
    else:
        assert f==k/(k-1+p**(-n))
    return f


@lru_cache(None)
def bracket(n,k,bits):
    low,high=Q(1),Q(2,1)/(1+k)
    def test(h):return (h-1)**n-pvalue(n,h,k)
    assert test(low)<0<test(high)
    for _ in range(bits):
        mid=(low+high)/2
        if test(mid)>0:
            high=mid
        else:
            low=mid
    assert test(low)<=0<test(high) and high-low<=Q(1,2**bits)
    return low,high


def qraw(z,t,k):
    x,f,g=z
    y,l,u=t
    v=axpy(x,-1,y)
    w=axpy(g,-1,u)
    return 2*(f-l-dot(u,v))-sq(w)-k/(1-k)*sq(axpy(v,-1,w))


def primitive(z,H,k):
    n=len(H)
    A=Q(1)
    sigma=Q(0)
    lhs=sq(z[0][0])
    rhs=Q(0)
    alt=Q(0)
    for (x,f,g),h in zip(z[:n],H,strict=True):
        p=1-k*h
        assert p>0
        A/=p
        sigma+=h*A
        J=sq(x)-2*f-sq(axpy(x,-1,g))/(1-k)
        assert J>=0
        rhs+=(1-k)*h*A*J
        alt+=h*A*(2*(1-k)*(f-z[-1][1])-(h-1)*sq(g))
    assert 1+k*sigma==A
    y,F,e=z[-1]
    rhs+=A*sq(y)+2*(1-k)*sigma*F+sigma*(1+sigma)*sq(e)
    alt-=sigma*(1+sigma)*sq(e)
    assert lhs-rhs==alt and alt>=0
    return 1+sigma


def pair_test(z,a,k):
    y,F,e=z[-1]
    s2=sq(e)
    R2=sq(z[0][0])
    D2=sq(axpy(y,-1,e))
    B=2*F-s2
    beta=k/(1-k)
    assert a*a*s2<=R2 and beta*D2<=B<=2*(dot(y,e)-s2)-beta*D2
    assert (1+beta*a)*D2+a*B+a*a*s2<=R2
    assert beta*B<=s2
    if not s2:
        assert B==0
    elif not beta or (1+beta*a)**2*s2>beta**2*R2:
        # The active cap on z is R-as. Square only nonnegative quantities.
        assert (B+(2*a+beta*a*a)*s2+beta*R2)**2 <= 4*(1+beta*a)**2*s2*R2
    assert 2*F*(2*a-1+beta*a*a)<=R2*(1+beta)


@lru_cache(None)
def majorant_A(n,h):
    """Upper enclosure for q^(-n) in the joint inequality on the oscillatory side."""
    r=h-1
    lo,hi=r,Q(2)
    def positive(p):
        return r**n*(p**n+h*sum(p**i for i in range(n)))>p**n
    assert 0<r<1 and positive(lo)
    while positive(hi):
        hi*=2
    S=(r**(-n)-1)/h
    for _ in range(128+int((hi*S).numerator.bit_length())):
        mid=(lo+hi)/2
        if positive(mid):
            lo=mid
        else:
            hi=mid
    assert positive(lo) and not positive(hi)
    assert (hi-lo)*S < Q(1,2**96)
    return 1+(1-lo)*S


def run(n,k,H,d,seed,primitive_only=False):
    x,fg=family(d,seed)
    R2=sq(x)
    z=[]
    active=set()
    for i in range(n+1):
        f,g,sig=fg(x,k)
        active.add(sig)
        z.append((x,f,g))
        if i!=n:
            x=axpy(x,-H[i],g)
    base=(scale(0,x),Q(0),scale(0,x))
    samples=z+[base]
    if k<1:
        for j,u in enumerate(samples):
            for i,v in enumerate(samples):
                if i==j:
                    continue
                assert qraw(u,v,k)>=0
        C["ordered_checks"]+=(n+2)*(n+1)
    else:
        assert all(a==g and 2*f==sq(a) for a,f,g in samples)
    C["changed_face"]+=int(len(active)>1)
    C["runs"]+=1
    if primitive_only:
        a=primitive(z,H,k)
        C["additional_primitive"]+=1
        if k>=0:
            pair_test(z,a,k)
        return
    h=H[0] if H else Q(0)
    p=1-k*h
    r=h-1
    if h<=2:
        slow=pvalue(n,h,k)
        assert all(sq(u[0])<=R2 for u in z)
    else:
        slow=Q(0)
    osc=abs(r)**n
    rate=max(slow,osc)
    assert sq(g)<=rate**2*R2
    C["curve"]+=1
    C["negative_p"]+=int(p<0)
    C["singular_p"]+=int(p==0)
    C["zero_or_two"]+=int(h in (0,2))
    C["equal_curvature"]+=int(k==1)
    if n==0 or k==1 or not 0<h<2:
        return
    assert rate>0
    if slow>=osc:
        assert p>0
        a=primitive(z,H,k)
        assert a*rate==1
        pair_test(z,a,k)
        C["progress_pairs"]+=1
        A=p**(-n)
        if slow==osc:
            C["balance"]+=1
    else:
        assert 0<r<1
        a=1/rate
        A=majorant_A(n,h)
        C["oscillatory_enclosed"]+=1
    assert sq(x)>=2*f>=sq(g)
    # The sum increases with A, so an upper enclosure suffices.
    assert 2*a*f + A*(sq(x)-2*f)+(a-1)*a*sq(g)<=R2
    C["joint"]+=1


C=Counter()
def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    curv=[Q(0),Q(1,2**44),Q(1,8),Q(1,4),Q(3,8),Q(2,3),Q(19,20),1-Q(1,2**37),Q(1)]
    dims=[2,3,7,17,37]
    ns=[0,1,2,3,5,8,11]
    for i,n in enumerate(ns):
        for j,k in enumerate(curv):
            steps={Q(0),Q(1,2**40),Q(1),Q(2),Q(7,2),2-Q(1,2**44),2/(1+k),Q(3,2),Q(4,3)}
            if k>=Q(1,2):
                steps.add(1/k)
            if k<1 and n:
                steps.update(bracket(n,k,128))
                C["switch_brackets"]+=1
            if not n:
                steps={Q(0)}
            for l,h in enumerate(sorted(steps)):
                run(n,k,[h]*n,dims[(i+j+l)%len(dims)],1787+999*i+38*j+l)
        print("Finished horizon",n,flush=True)
    for d in dims:
        run(3,Q(1,4),[Q(52,45),Q(53,32),Q(52,45)],d,591+d,True)
        for k in (Q(-1,1000),Q(-3),Q(-31,2)):
            for n in (1,4,9):
                lo,hi=Q(1),Q(2)
                for _ in range(96):
                    mid=(lo+hi)/2
                    p=1-k*mid
                    if (mid-1)**n*(1+mid*sum(p**(-i) for i in range(1,n+1)))>1:
                        hi=mid
                    else:
                        lo=mid
                run(n,k,[lo]*n,d,187+d+n,True)
    report=dict(counts=C,dimensions=dims,horizons=ns,ratios=list(map(str,curv)))
    print(json.dumps(report,indent=2,sort_keys=True))
    if a.out:
        a.out.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
