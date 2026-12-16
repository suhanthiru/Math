"""Exact boundary tests, rotated extremizers, and negative controls. No solver."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json

from target import branches, bracket, check_examples, objective
from certificate import make_dual, verify_dual


def dot(u,v):
    return sum(x*y for x,y in zip(u,v))


def add(u,v,c=Q(1)):
    return [x+c*y for x,y in zip(u,v)]


def scale(c,u):
    return [c*x for x in u]


def rotate(u):
    """Rational Householder map, its own inverse."""
    z = [Q(i+2) for i in range(len(u))]
    return add(u,z,-2*dot(u,z)/dot(z,z))


def high_dimensional(n,h,k,d,mixture):
    # A non-axis-aligned orthogonal direct sum. When mixture is false,
    # all coordinates use distinct, nonoptimal breakpoints.
    a,c = branches(n,h,k)
    if mixture:
        assert a == c and 0 < a < 1
    x0 = [Q(4,5),Q(3,5)] + [Q(0)]*(d-2) if mixture else [Q(i+1,d*d) for i in range(d)]
    taus = [x0[0]*a]+[None]*(d-1) if mixture else [Q(i+1,2*d**3) for i in range(d)]
    x = rotate(x0)
    assert rotate(x) == x0
    assert dot(x,x) == dot(x0,x0)
    data = []
    for _ in range(n+1):
        f,g = zip(*(objective(xi,k,tau) for xi,tau in zip(rotate(x),taus)))
        g = rotate(g)
        data.append((x,sum(f),g))
        x = add(x,g,-h)
    g0,gn = data[0][2],data[-1][2]
    gap = max(a,c)**2*dot(x0,x0)-dot(gn,gn)
    assert gap >= 0
    if mixture:
        assert gap == 0
        assert data[-1][0] == gn
        # Verify the decomposition recovered from the first two gradients.
        p,r = 1-k*h,h-1
        g1 = data[1][2]
        u = scale(1/(p+r),add(g1,g0,r))
        v = add(g0,u,-1)
        assert dot(u,v)==0 and dot(u,u)>0 and dot(v,v)>0
        for i,(_,_,g) in enumerate(data):
            assert g == add(scale(p**i,u),v,(-r)**i)
    data.append(([Q(0)]*d,Q(0),[Q(0)]*d))
    for i,j in product(range(n+2),repeat=2):
        xi,fi,gi = data[i]
        xj,fj,gj = data[j]
        dx,dg = add(xi,xj,-1),add(gi,gj,-1)
        slack = (1-k)*2*(fi-fj-dot(gj,dx))-dot(dg,dg)+2*k*dot(dg,dx)-k*dot(dx,dx)
        assert slack >= 0
        if mixture and (i != n+1 and j != n+1):
            assert slack == 0
    return dict(n=n,h=str(h),kappa=str(k),dimension=d,mixture=mixture,
                all_pairs=len(data)**2,exact_equality=(gap==0))


def check_singularities():
    count = 0
    ks = [Q(0),Q(1,10**6),Q(1,4),Q(2,3),Q(9,10),Q(999,1000),Q(1)]
    for n,k in product([0,1,2,3,4,5,7,11],ks):
        steps = {Q(0),Q(1,1000),Q(1,2),Q(1),Q(4,3),Q(3,2),Q(2),2/(1+k),Q(19999,10000)}
        if k>=Q(1,2):
            steps.add(1/k)
        if n>0 and k<1:
            lo,hi = bracket(n,k,38)
            assert 1 < lo <= hi < 2/(1+k)
            assert branches(n,lo,k)[0] >= branches(n,lo,k)[1]
            assert branches(n,hi,k)[0] <= branches(n,hi,k)[1]
            steps.update((lo,hi))
        for h in sorted(steps):
            a,c = branches(n,h,k)
            p = 1-h*k
            if not k:
                assert a == 1/(1+n*h)
            elif n==0 or p!=0:
                assert a == k/(k-1+p**(-n))
            else:
                assert a==0
            if p<=0:
                assert a<=c
            if k==1:
                assert max(a,c) == c
            if n==0 or h==0 or h==2:
                assert max(a,c) == 1
            check_examples(n,h,k)
            count+=1
    return count


def check_enclosures():
    """Check both exact balance signs and outward decimal display."""
    from evaluate import enclose, interval
    count = 0
    ratios = [Q(0), Q(1, 10**9), Q(1, 4), Q(3, 8), Q(9, 10), 1-Q(1, 10**9), Q(1)]
    for n, k, digits in product([1, 2, 3, 7, 20], ratios, [3, 13, 35]):
        lo, hi, low, high = enclose(n, k, digits)
        assert 1 <= lo <= hi <= 2/(1+k)
        assert hi-lo <= Q(1, 2**(4*digits+32))
        # Independent comparison by polynomial cross multiplication.
        for t, sign in [(lo, 1), (hi, -1)]:
            p = 1-k*t
            den = p**n+t*sum(p**i for i in range(n))
            assert den >= 1 and sign*(p**n-den*(t-1)**n) >= 0
        assert (low, high) == ((lo-1)**n, (hi-1)**n)
        for a, b in [(lo, hi), (low, high), (lo/7, hi/7),
                     (low*Q(7, 3), high*Q(7, 3)), (-high, -low)]:
            text = interval(a, b, digits)
            values = list(map(Q, text.strip('[]').split(', ')))
            assert values[0] <= a <= b <= values[-1]
        count += 1
    return count


def negative_controls():
    n,h,k,p,H = 2,Q(3,2),Q(0),Q(1),Q(3,2)
    tests = []
    for name in ['missing_edge','flipped_sign','missing_square','wrong_constant','wrong_square']:
        d,lam,sq = make_dual(n,h,k,p,H)
        if name=='missing_edge':
            del lam[1,0]
        if name=='flipped_sign':
            lam[0,1] *= -1
        if name=='missing_square':
            sq.clear()
        if name=='wrong_constant':
            d += Q(1,10**18)
        if name=='wrong_square':
            sq[0][1][0] += Q(1,10**25)
        try:
            verify_dual(n,h,k,(d,lam,sq))
        except AssertionError:
            tests.append(name)
        else:
            raise ValueError('Bad certificate accepted: '+name)
    # Convex, unit L: in unit-step coordinates on the quadratic, H_N < 0
    # past balance, despite all directed interpolation slacks being zero.
    h=Q(8,5)
    x = Q(1)
    f,gsq = [],[]
    for _ in range(n+1):
        f.append(h*x*x/2)
        gsq.append((h*x)**2)
        x *= 1-h
    history = 2*h*sum(t-f[-1] for t in f[:-1])-(h-1)*sum(gsq[:-1])-n*(1+n*h)*gsq[-1]
    assert history == h*(1-(1+n*h)**2*(h-1)**(2*n)) < 0
    return dict(rejected=tests,false_extension_at_h_8_5_N_2_k_0=str(history))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    pairs = [(1,Q(4,3),Q(1,4)),(2,Q(4,3),Q(3,8)),(2,Q(3,2),Q(0))]
    checks = [high_dimensional(n,h,k,d,True) for n,h,k in pairs for d in [2,5,13,37]]
    checks += [high_dimensional(7,h,k,11,False) for h,k in
              [(Q(1,2),Q(1,10)),(Q(3,2),Q(1,10)),(Q(5,3),Q(3,5)),(Q(7,4),Q(4,5)),(Q(2),Q(0))]]
    result = dict(cases=check_singularities(),rotations=checks,negative=negative_controls(),
                  switch_enclosures=check_enclosures())
    Path('results/stress.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['cases'],'boundary and rational tests;',len(checks),'higher-dimensional tests')
    print(result['switch_enclosures'], 'optimal step and value enclosures')
    print(result['negative'])
