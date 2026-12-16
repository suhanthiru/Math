"""Integer certificate for Erdős 617. Only the Python standard library is used.

See finite-proof.md for the mathematical implications checked here.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt

INF = 10**9


def B(t):
    return comb(t, 2)


def ceil(n, d):
    return -(-n // d)


def T(n, k):
    q, a = divmod(n, k)
    return k * B(q) + a*q


@cache
def vectors(n, k, least=0):
    """Nondecreasing k-tuples with sum n."""
    if k == 0:
        return [()] if n == 0 else []
    return [(i,) + tail for i in range(least, n//k + 1)
            for tail in vectors(n-i, k-1, i)]


def weights(n, deficits, bound):
    if not deficits:
        if not n:
            yield ()
        return
    for v in range(min(n, bound)+1):
        for tail in weights(n-v, deficits[1:], bound):
            if tail and deficits[0] == deficits[1] and v > tail[0]:
                continue
            yield (v,) + tail


def light_test(d, v, incidence, H, W, budget):
    if W < 3:
        return True
    light = [f for b, f in zip(d, incidence) if not b]
    heavy = [(z, f) for b, z, f in zip(d, v, incidence) if b]
    if not light:
        return True
    total = sum(f for z, f in heavy)
    left = max(0, sum(light)-3*H)
    cost = 0
    for z, f in sorted(heavy):
        forced = max(0, 2*f-total-H)
        cost += forced*z
        left -= forced
    for z, f in sorted(heavy):
        chosen = min(max(0, left), f-max(0, 2*f-total-H))
        cost += chosen*z
        left -= chosen
    return left <= 0 and W*cost <= max(W, max(light))*budget


def misses(w, d, rest, h, W, a, L, cutoff):
    """Upper bound on the least miss count for a visitor with support h."""
    m = w-d-1
    if h == 2:
        m = min(m, w//2, 1+isqrt(1+d*max(rest)))
        if W >= 3 and (not d or not max(rest)):
            m = min(m, 1)
    else:
        g = w+max(x*y for x, y in combinations(rest+(d,), 2))
        m = min(m, isqrt(B(h)*g))
        if h == 3:
            # The three missed lists have lengths p <= u <= z.
            extra = sum(sorted(rest)[-2:])
            while m and not any(m*u*z <= g*(m+u+z) and
                                2*w-d-extra-m-u-z <= a+cutoff
                                for u in range(m, w) for z in range(u, w)):
                m -= 1
    if not d and m < W:
        return -1
    if m and L-m > 2*cutoff:
        return 0 if d else -1
    return m


@cache
def choices(w, d, rest, a, gamma, H, W, cutoff, f, v, light):
    """(count, support surplus, minimum additional degree sum)."""
    L = max(0, w-d+gamma-2*a)
    caps = [misses(w, d, rest, j+2, W, a, L, cutoff)
            for j in range(min(H+1, len(rest)))]
    out = [(0, 0, 0, 0)]
    for c in range(1, f+1):
        for h, marked in ((h, z) for h in range(H+1) for z in range(min(c,light)+1)):
            price = INF
            for types in vectors(h, c-marked):
                if types and types[-1] >= len(caps):
                    continue
                p = sorted([caps[i] for i in types]+[min(1,caps[0])]*marked)
                if p[0] < 0:
                    continue
                value = 0
                for t in range(d+1, c+1):
                    req = max(W, w*(t-d-1))
                    if req > sum(p[:t])+B(t)-T(t, len(rest)+1):
                        value = INF
                        break
                    value = max(value, L-p[d]-v)
                    # Vertex cover of the missing graph has size at least t-d.
                    value = max(value, ceil((t-d+1)*(L-v), 2)-sum(p[:t]))
                    if t > 1:
                        costs = sorted(max(0, L-i-j)
                                       for i, j in combinations(p[:t], 2))
                        count = max(0, req-sum(p[:t]))
                        value = max(value, ceil(sum(costs[:count]), t-1))
                price = min(price, value)
            if price < INF:
                out.append((c, h, marked, price))
    return out


def feasible(r, k, n, s, limit, q, gamma, W):
    w, a, x = r-1, s-r, n-k*r
    E = 2*limit-n*(s-1)
    for lam in range(E//q+1):
        cutoff = E-(q-1)*lam
        for D in range(k*(a-1)+lam-2*x+1):
            m = k+D+x
            H = k*(a-1)+lam-2*x-D
            for d in vectors(D, k):
                if d[-1] >= w:
                    continue
                for v in weights(lam, d, cutoff):
                    f = [1+b+a+z for b,z in zip(d,v)]
                    budget = E-sum((w-b)*z for b,z in zip(d,v))
                    if min(f)<0 or max(f)>m or budget<0:
                        continue
                    if not light_test(d, v, f, H, W, budget):
                        continue
                    light=max(0,sum(f[:d.count(0)])-3*H) if W>=3 else 0
                    # A heavy pivot meeting every visitor accounts for at
                    # least one incidence on each support of size >= 3.
                    piv=next((i for i in range(k) if d[i] and f[i]==m),None)
                    if piv is not None and W>=3:
                        light=max(0,sum(f[:d.count(0)])-2*H)
                    states = {(0,0,0): 0}
                    for i in range(k):
                        rows = choices(w, d[i], d[:i]+d[i+1:], a, gamma,
                                       H, W, cutoff, f[i], v[i],
                                       light if piv in (i,None) else 0)
                        nxt = {}
                        for c,h,z,cost in rows:
                            for (used,j,billed), paid in states.items():
                                idx = used+c, j+h, billed+z
                                if used+c<=m and j+h<=H and paid+cost<=budget and billed+z<=light:
                                    nxt[idx] = min(nxt.get(idx, INF), paid+cost)
                        states = nxt
                    if (m,H,light) in states:
                        return d,v,H,states[m,H,light],budget
    return None


def verify(r):
    w = r-1
    N = [0, w]
    tests = []

    def cap(k, n):
        return B(n)-w*(T(n,r)+(k-1 if n>k*r else 0))

    def removal(k, n, s, limit=None):
        tail = floor(k-1,n-s)
        if s<r:
            return B(s)+tail
        u = s-r+1
        W = max(u,w*(u-1))
        L = max(0,n-s-N[k-2])
        tri = n-s-N[k-3]-3 if k>=3 else INF
        price = W
        # Minimum feasible matching size by the Tutte-Berge formula.
        for j in range(1, (s-1)//2+1):
            price = max(price, j*L-B(2*j), min(j*L-j*j,tri))
            if 2*j>=u and any(B(s-1)-B(s-1-i)+B(2*(j-i)+1)>=W
                              for i in range(j+1) if i<j or j>=u):
                break
        # If no minimum root can leave a degree L-1 vertex, missing
        # edges with a minimum endpoint have a stronger pair inequality.
        if (limit is not None and k>=3 and j>=2 and L>=r and W>4):
            upper=limit-B(s)-price
            if B(L)+(L-r)*w+floor(k-2,n-s-L)>upper or (
                    L==r and B(L)+(n-s-L-N[k-3]-1)+floor(k-2,n-s-L)>upper):
                price=max(price,min(tri,2*L-(2 if W>9 and L>=7 else 3)))
        return B(s)+price+tail

    @cache
    def floor(k,n):
        if n>N[k]:
            return INF
        if k==1 or n<=k*w:
            return T(n,k)
        lo = min(max(ceil(n*(s-1),2),removal(k,n,s))
                 for s in range(max(1,n-N[k-1]),n+1))
        return max(lo, certified.get((k,n),0))

    def exclude(k,n,limit):
        for s in range(max(1,n-N[k-1]),2*limit//n+2):
            low = max(removal(k,n,s,limit),ceil(n*(s-1),2))
            if low>limit:
                continue
            other = (B(n)-low)//w
            if n==k*r and other < T(n,r)+k-1:
                q=r
            elif k>=4:
                q=max(1,ceil((3*k-2)*n-2*k*(k-1)*r-2*other,k))
            else:
                q=1
            W=1
            if n-r>N[k-1] or r*(s-1)-B(r)+1+floor(k-1,n-r)>limit:
                W=max([1]+[h*(r//k)+min(h,r%k)-B(h+1) for h in range(1,k+1)])
            gamma=n-2*r-N[k-2]
            tests.append((k,n,s,limit,q,gamma,W))
            result=feasible(r,k,n,s,limit,q,gamma,W)
            if result is not None:
                raise ValueError((r,tests[-1],result))

    certified = {}
    for k in range(2,r):
        exclude(k,k*r+1,min(cap(k,k*r+1),k*B(r)+B(r+1)))
        N.append(k*r-int(k==2 and r>=6))
        # Intermediate claims needed by later deletions.
        if r>=12 and k==3:
            exclude(k,k*r,cap(k,k*r))
            N[k]-=1
        if r>=12 and k==4:
            value=486 if r==15 else 2*r*(r+1)
            exclude(k,k*r,value-1)
            certified[k,k*r]=value
        if r in (13,14,15) and k==5:
            value = {13:446,14:522,15:603}[r]
            exclude(k,k*r,value-1)
            certified[k,k*r]=value
        if r==15 and k==6:
            exclude(k,k*r,709)
            certified[k,k*r]=710
    return tests


if __name__ == '__main__':
    for order in range(3,16):
        cases=verify(order)
        print('verified',order,'row tests',cases)
