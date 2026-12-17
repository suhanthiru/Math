"""Rational controls for the smooth-penalty first-branch calculation.

This tests direct proximal evaluations, including the scaled branch tie
and arbitrary data in the polynomial identity. It is not a proof by sampling.
Uses only the standard library. No seeds or tolerances.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions are required")

def progress(p, h, n):
    return 1 + h*sum((p**(-j) for j in range(1,n+1)), Q(0))

def run(beta, m, h, n, R, counts):
    assert beta>=0 and m>0 and m*beta<1 and 0<=h<=2 and R>=0
    p=1-h*beta/(1+beta)
    he=h/(1+m)
    if n and p<=0:
        assert he>1
        counts["excluded_nonpositive_p"]+=1
        return
    a=progress(p,h,n)
    ae=progress(p,he,n)
    assert ae==(a+m)/(1+m)
    active = abs(1-he)**n * ae <= 1
    usual = abs(1-h)**n * a <= 1
    assert active or not usual
    if active and not usual:
        counts["extended_range"]+=1
    if n and he>1 and abs(1-he)**n * ae == 1:
        counts["nonzero_switch"]+=1
    if beta==0 and active:
        counts["convex_active"]+=1
    r=1-beta*m
    b=1+beta*a
    d=2*a+m+beta*a*a
    tau=R/d
    z=a*r*tau
    u=b*tau
    assert z+(a+m)*u==R
    assert r*u-beta*z==r*tau
    assert m*u*u+2*u*z-beta*z*z/r==R*R/d
    # Preserve the geometric factor p while rescaling the envelope.
    k_eff=(1+m)*beta/(1+beta)
    assert 1-k_eff*he==p and k_eff/(1-k_eff)==(1+m)*beta/r
    # Direct C1 Huber penalty with curvatures 1/m and beta.
    def obj(t):
        return (t*t-r*max(abs(t)-m*tau,0)**2)/(2*m)
    def gradient(t):
        return (t-r*(max(t-m*tau,0)+min(t+m*tau,0)))/m
    def prox(t):
        if abs(t)<=(1+m)*tau:
            w=m*t/(1+m)
        else:
            w=(t-(1 if t>=0 else -1)*r*tau)/(1+beta)
        assert w+gradient(w)==t
        return w
    x=R
    assert prox(0)==0 and obj(0)==0
    for i in range(n+1):
        w=prox(x)
        e=x-w
        assert w>=m*tau
        assert x==z+(progress(p,h,n-i)+m)*u
        assert e==u*p**(i-n)
        counts["prox_points"]+=1
        if i<n:
            x-=h*e
    G=obj(w)-obj(Q(0))
    assert w==(a+m)*tau and e==u
    assert G==R*R/(2*d)
    assert b*(w-m*e)**2+r*(a+m)*(2*G+a*e*e)==r*R*R
    assert 2*e*w-beta*w*w-m*e*e==2*r*G
    assert G<=R*R/(2*a*(2+beta*a))
    if R:
        assert G<R*R/(2*a*(2+beta*a))
    # The example still exists off the certified branch. Do not infer optimality there.
    counts["active_runs" if active else "example_only_runs"]+=1

def verify_identity():
    # Polynomial in m, beta, a, w, e, G. It suffices to check dimension one
    # because the identity is quadratic in the vectors and affine in G.
    # Degrees are at most 3, 3, 4, 2, 2, 1 in these variables.
    num=0
    for m,beta,a,w,e,G in product(range(-1,3),range(-1,3),range(-1,4),
                                    range(-1,2),range(-1,2),range(2)):
        r,b,d = 1-beta*m,1+beta*a,2*a+m+beta*a*a
        lhs=b*(w-m*e)**2+r*(a+m)*(2*G+a*e*e)-2*r*d*G
        rhs=(b*w-(a+m)*e)**2+a*b*(2*e*w-beta*w*w-m*e*e-2*r*G)
        assert lhs==rhs
        num+=1
    return num

def general_pairs():
    """Prescribe unrelated feasible z and tau, including both boundary rays."""
    num=0
    for beta,m,n,h in product([Q(0),Q(1,3),Q(5,19),Q(2)],
                               [Q(1,5),Q(1,3),Q(1,2**20)],[0,1,2,3,6],
                               [Q(0),Q(1,3),Q(1),Q(4,3),Q(8,5),Q(2)]):
        p=1-h*beta/(1+beta)
        if n and p<=0: continue
        a=progress(p,h,n)
        r=1-beta*m
        b=1+beta*a
        d=2*a+m+beta*a*a
        for z,tau in product([Q(0),Q(1,2),Q(2,3)],[Q(0),Q(1,7),Q(3)]):
            s=tau+beta*z/r
            R=z+(a+m)*s
            x=R
            for j in range(n,-1,-1):
                assert x==z+(progress(p,h,j)+m)*s
                assert x>=(1+m)*tau
                w=(x-r*tau)/(1+beta)
                e=x-w
                assert e==s*p**(-j)
                assert e==w/m-(r/m)*max(w-m*tau,0)
                if j: x-=h*e
            G=(w*w-r*max(w-m*tau,0)**2)/(2*m)
            assert w==z+m*s and e==s
            assert 2*r*G==r*m*s*s+2*r*s*z-beta*z*z
            q=(1+m)*s
            phi=(1+m)*(G+s*s/2)
            assert z+(a+m)*q/(1+m)==R
            assert 2*phi==q*q+2*q*z-(1+m)*beta*z*z/r
            assert r*(R*R-2*d*G)==(b*z-a*r*s)**2
            if z==0: assert s==R/(a+m)
            for v in [Q(-1),m*tau,Q(0),w,w+1]:
                U=v*v/(2*m)
                low=G+e*(v-w)+beta*(v-w)**2/2
                Fv=(v*v-r*max(abs(v)-m*tau,0)**2)/(2*m)
                z0=m*(e-beta*w)/r
                S=2*e*w-beta*w*w-m*e*e-2*r*G
                assert U-low == r*(v-z0)**2/(2*m)+S/(2*r)
                assert low<=Fv<=U and S==0 and z0==m*tau
            num+=1
    return num

def main():
    counts=Counter()
    for beta,m in [(Q(0), Q(1,5)),(Q(0),Q(3)),(Q(5,19),Q(1,5)),
        (Q(1,3),Q(1,15)),(Q(1,3),Q(1,2)),(Q(2),Q(1,8)),
        (Q(4),Q(1,4)-Q(1,2**20)),(Q(31),Q(1,64)),
        (Q(1,1024),Q(1,1024)),(Q(1),Q(1,2**40))]:
        for n,h in product([0,1,2,3,5,10,17],
            [Q(0), Q(1,2**20), Q(1,3), Q(1), Q(5,4), Q(4,3), Q(3,2),
             Q(8,5)-Q(1,2**30), Q(8,5), Q(8,5)+Q(1,2**30),
             Q(7,4), Q(2)-Q(1,2**20), Q(2)]):
            run(beta,m,h,n,Q(7,5),counts)
        run(beta,m,Q(1),3,Q(0),counts)
    assert counts["nonzero_switch"] and counts["extended_range"]
    # Equal-curvature extension with p of either sign, including zero.
    for beta,n,h in product([Q(1,3),Q(1),Q(2),Q(4)],[0,1,2,7],[Q(0),Q(1),Q(5,4),Q(3,2),Q(2)]):
        R=Q(7,5)
        p=1-h*beta/(1+beta)
        x=R
        for _ in range(n):
            x-=h*(x-x/(1+beta))
        G=beta*(x/(1+beta))**2/2
        assert G==beta*p**(2*n)*R**2/(2*(1+beta)**2)
        if p>0 or n==0:
            a=progress(p,h,n)
            assert G==R*R/(2*(2*a+1/beta+beta*a*a))
        counts["equal_curvature"]+=1
    print("Polynomial identity nodes",verify_identity())
    print("General pairs checked",general_pairs())
    for key in sorted(counts):
        print(key,counts[key])

if __name__=="__main__":
    main()
