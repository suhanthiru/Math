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
def coarse_price(w,k,d,W,L,v,p):
    t = len(p)
    if t<=d:
        return 0
    req = max(W,w*(t-d-1))
    count = max(0,req-sum(p))
    if count>B(t)-T(t,k):
        return INF
    value = coarse_price(w,k,d,W,L,v,p[:-1])
    if value==INF:
        return INF
    value = max(value,L-p[d]-v,ceil((t-d+1)*(L-v),2)-sum(p))
    if count:
        charges = sorted(max(0,L-i-j) for i,j in combinations(p,2))
        value = max(value,ceil(sum(charges[:count]),t-1))
    return value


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
                value = coarse_price(w,len(rest)+1,d,W,L,v,tuple(p))
                price = min(price, value)
            if price < INF:
                out.append((c, h, marked, price))
    return tuple(out)


@cache
def triple_bounds(w, d, rest, W, a, cutoff):
    """Largest possible first miss count and least possible degree excess."""
    b, c = rest[-2:]
    max_first, max_sum = -1, -1
    for p in range(W if not d else 0, w-d):
        for t in range(p, w):
            for u in range(t, w):
                if 2*w-d-b-c-p-t-u > a+cutoff:
                    continue
                # Use the two largest other deficits in the more generous order.
                basic = min(w,p+t)*u + min(w,p+u)*t + min(w,t+u)*p
                if p*t*u <= basic + d*(c*u+b*t) + b*c*p:
                    max_first = max(max_first, p)
                    max_sum = max(max_sum, p+t+u)
    return max_first, max(0, 2*w-d-b-c-max_sum-a)


@cache
def double_ranks(products, w, count):
    """Upper bounds on the sorted miss counts of unmarked doubles."""
    ranks = [1]*count
    for product in products:
        cap = 1+isqrt(1+product)
        for t in range(1, count+1):
            while cap>=t and (t-1)*w > product+2*t*cap-cap*cap+B(t):
                cap -= 1
            if cap<=1:
                break
            ranks.append(cap)
    return tuple(sorted(ranks, reverse=True)[:count])


@cache
def visitor_floor(L, v, reserved, limits, marked):
    """Minimum total visitor charge for each possible sum of misses."""
    if not limits:
        return (0,)
    prev = visitor_floor(L,v,reserved,limits[:-1],min(marked,len(limits)-1))
    out = [INF]*(len(prev)+limits[-1])
    minimum = v if len(limits)<=marked else 0
    for p in range(limits[-1]+1):
        cost = max(minimum,L-v-p-reserved//p) if p else minimum
        for m,total in enumerate(prev):
            out[m+p] = min(out[m+p],total+cost)
    return tuple(out)


@cache
def prefix_cost(w,k,d,a,L,v,W,x,p,marked):
    """Tests on the original clique and a prescribed prefix of visitors."""
    t = len(p)
    required = max(W,w*(t-d-1))
    least = max(0,required-B(t)+T(t,k))
    if least>sum(p):
        return INF
    lower = []
    size = w-d
    for m in range(least,sum(p)+1):
        count = max(0,required-m)
        edges = B(t)-count
        bill = 0
        if count:
            bill = max(0,ceil(L*count,t-1)-m,L-min(m,sum(sorted(p)[-2:])))
        colors = (1+isqrt(1+8*edges))//2
        bill = max(bill,(t-colors)*size-t*a+colors*x-m)
        room = size-x
        if room>0:
            cap = max(0,size-a-max(0,min(p)+m-sum(p)))
            degree_sum = 2*cap*edges-min(cap,v)*max(0,edges-B(t-marked))
            weight = (room+isqrt(room**2+4*room*degree_sum))//2
            bill = max(bill,t*(size-a)-m-weight)
        lower.append((m,bill,ceil((t-d+1)*(L-v),2)-m))

    # Ignoring costs above 4w+1 is a relaxation. Reserve b for row members.
    best = 4*w+1
    for b in range(4*w+1):
        if b>=best:
            break
        curve = visitor_floor(L,v,b,p,marked)
        for m,bill,total in lower:
            best = min(best,max(total,b+max(bill,curve[m])))
    return best


@cache
def conflict_limit(w, rest, count):
    """Maximum total missing pairs among count doubles in the same row."""
    if count<2:
        return 0

    def by_matching(h):
        if 2*h>=count:
            return B(count)
        return max(B(2*h+1), B(count)-B(count-h))

    total, separate = 0, 0
    for b in rest:
        threshold = w-b
        if len(rest)>1:
            threshold -= isqrt(w+b*max(rest))
        h = 0
        for t in range(1,count//2+1):
            if t*threshold > w*(b+1)-2*t*b+B(2*t):
                break
            h = t
        total += h
        separate += by_matching(h)
    return min(by_matching(total),separate)


@cache
def conflict_test(w, d, rest, W, ranks, count, z, exact):
    """Test count doubles, including z known light partners."""
    if count<=d:
        return True
    ell = rest.count(0)
    unmarked = count-z
    other_misses = sum(ranks[:unmarked])
    lights = z+conflict_limit(w,(0,)*ell,z) if z else 0
    if z and 2*(w-isqrt(w))>w+B(4):
        # The conflicts within C_i plus the marked visitors are covered
        # by ell stars or triangles. Count every star center once.
        lights = min(lights, max(B(z+1)-B(z+1-t)+3*(ell-t)
                                 for t in range(min(z,ell)+1)))
    if z>d and max(W,w*(z-d-1))>lights:
        return False
    forced = 0
    if W>=3 and d and exact:
        if unmarked and not rest[-1]:
            return False
        forced = T(unmarked,len(rest)+1-ell)
    maxmissing = min(z+conflict_limit(w,rest,count),
                     lights+B(count)-B(z)-forced)
    return max(W,w*(count-d-1))<=maxmissing+other_misses


@cache
def detailed_choices(w,d,rest,a,gamma,H,W,cutoff,f,v,zmax,x,transfer):
    """Reprice a surviving row with the extra constraints of Section 5."""
    k = len(rest)+1
    L = max(0,w-d+gamma-2*a)
    caps = [misses(w,d,rest,j+2,W,a,L,cutoff)
            for j in range(min(H+1,k-1))]
    triple_price = 0
    if len(caps)>1:
        bound,triple_price = triple_bounds(w,d,rest,W,a,cutoff)
        caps[1] = min(caps[1],bound)
    products = tuple(d*y for y in rest if W<3 or y>0)
    ranks = double_ranks(products,w,f)
    out = []
    for c,h,z,old in choices(w,d,rest,a,gamma,H,W,cutoff,f,v,zmax):
        extra = INF
        for types in vectors(h,c-z):
            if types and types[-1]>=len(caps):
                continue
            if not conflict_test(w,d,rest,W,ranks,z+types.count(0),z,not transfer):
                continue
            # Marked doubles first. Order the others by their bounds.
            other = [caps[i] for i in types if i>0]
            other += [min(caps[0],u) for u in ranks[:types.count(0)]]
            p = (min(1,caps[0]),)*z + tuple(sorted(other))
            if min(p,default=0)<0:
                continue
            value = z*v if transfer else 0
            for t in range(c,d,-1):
                charge = min(z,t) if transfer else 0
                value = max(value,prefix_cost(w,k,d,a,L,v,W,x,p[:t],charge))
                if value>=extra:
                    break
            extra = min(extra,value)
        if extra==INF:
            continue
        cost = max(old,extra)
        if transfer and d==0:
            # These members may have paid the charges on heavy visitors.
            cost = 0
        if d==0 and W>=3:
            cost = max(cost,triple_price*(2*c-h))
        out.append((c,h,z,cost))
    return out


def detailed_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget,transfer):
    count = d.count(0)
    available = sum(min(W,u) if transfer else u for u in f[:count])
    rows = []
    for i in range(k):
        zmax = min(f[i],available) if d[i] and W>=3 else 0
        rows.append(detailed_choices(w,d[i],d[:i]+d[i+1:],a,gamma,H,W,
                                     cutoff,f[i],v[i],zmax,x,transfer))
    # In the W>=3 branch, fix the number assigned to light rows.
    for cL in range(H+1) if W>=3 and count else [0]:
        Z = max(0,available-2*H-cL) if W>=3 else 0
        upper = available if W>=3 and not transfer else Z
        states = {(0,0,0):0}
        for i,opts in enumerate(rows):
            nxt = {}
            for c,h,z,cost in opts:
                if d[i] and z<Z-m+f[i]:
                    continue
                for (used,j,billed),paid in states.items():
                    idx = used+c,j+h,billed+z
                    if W>=3 and i==count-1 and used+c!=cL:
                        continue
                    if used+c<=m and j+h<=H and billed+z<=upper and paid+cost<=budget:
                        nxt[idx] = min(nxt.get(idx,INF),paid+cost)
            states = nxt
        if any((m,H,t) in states for t in range(Z,upper+1)):
            return True
    return False


def improve_packing(r,k,n,s,lam,q):
    if k<4:
        return q
    while True:
        other = (B(n)-ceil(n*(s-1)+q*lam,2))//(r-1)
        want = ceil((3*k-2)*n-2*k*(k-1)*r-2*other,k)
        if n==k*r and other<T(n,r)+k-1:
            want = max(want,r)
        if want<=q or want*k>n:
            return max(q,want)
        q = want


@cache
def single_swap(w, a, gamma, W, d, v, b, u, f):
    """A double assigned to deficit d, with other support of deficit b.
    Return a lower bound for its charge, in hundredths, rounded down.
    """
    if not f:
        return INF
    best = INF
    for p in range(W if not d else 0, w-d):
        for q in range(max(p, W if not b else 0), w-b):
            if p+q>w or (p-1)*(q-1)>1+d*b:
                continue
            e0 = max(0, w-d-b-a-p-q)
            gap = max(0, v-e0, w-b+gamma-2*a-u-q-e0)
            best = min(best, 100*e0 + 100*min(f,q)*gap//f)
    return best


@cache
def double_capacity(w, k, d, largest, W, L, cutoff, f):
    p = min(w-d-1, w//2, 1+isqrt(1+d*largest))
    if W>=3 and (not d or not largest):
        p = min(p,1)
    if L-p>2*cutoff:
        p = 0
    if d==0 and p<W:
        return 0
    for c in range(d+1,f+1):
        if max(W,w*(c-d-1)) > c*p+B(c)-T(c,k):
            return c-1
    return f


def swap_test(w, k, d, v, f, a, gamma, W, cutoff, need, budget):
    """Assign at least need doubles to the cheapest available slots."""
    if need<=0:
        return True
    slots = []
    budget *= 100
    for i in range(k):
        L = max(0, w-d[i]+gamma-2*a)
        largest = d[-1] if i<k-1 else d[-2]
        cap = double_capacity(w,k,d[i],largest,W,L,cutoff,f[i])
        if cap:
            price = min(single_swap(w,a,gamma,W,d[i],v[i],d[j],v[j],f[j])
                        for j in range(k) if j!=i)
            slots.append((price,cap))
    for price,cap in sorted(slots):
        buy = min(need,cap)
        budget -= buy * price
        need -= buy
        if not need:
            return budget>=0
    return False


@cache
def maxima(opts):
    return max(c for c,h,z,u in opts),max(c-h for c,h,z,u in opts),max(z for c,h,z,u in opts)


def combine(rows,m,H,light,budget):
    # Suffix caps limit the totals that the remaining rows can supply.
    caps = [maxima(opts) for opts in rows]
    counts, doubles, marks = map(sum,zip(*caps))
    if counts<m or doubles<m-H or marks<light:
        return INF
    states = {(0,0,0):0}
    for opts,(count,extra,mark) in zip(rows,caps):
        counts -= count
        doubles -= extra
        marks -= mark
        nxt = {}
        for c,h,z,cost in opts:
            if cost>budget:
                continue
            for (used,j,billed),paid in states.items():
                u,g,y = used+c,j+h,billed+z
                if (m-counts<=u<=m and g<=H and light-marks<=y<=light
                        and u-g>=m-H-doubles and paid+cost<=budget):
                    key = u,g,y
                    if paid+cost<nxt.get(key,INF):
                        nxt[key] = paid+cost
        if not nxt:
            return INF
        states=nxt
    return states.get((m,H,light),INF)


def feasible(r, k, n, s, limit, q, gamma, W):
    w, a, x = r-1, s-r, n-k*r
    E = 2*limit-n*(s-1)
    for lam in range(E//q+1):
        packing = improve_packing(r,k,n,s,lam,q)
        if packing*k>n or packing*lam>E:
            continue
        cutoff = E-(packing-1)*lam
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
                    if not swap_test(w,k,d,v,f,a,gamma,W,cutoff,m-H,budget):
                        continue
                    light=max(0,sum(f[:d.count(0)])-3*H) if W>=3 else 0
                    # A heavy pivot meeting every visitor accounts for at
                    # least one incidence on each support of size >= 3.
                    piv=next((i for i in range(k) if d[i] and f[i]==m),None)
                    if piv is not None and W>=3:
                        light=max(0,sum(f[:d.count(0)])-2*H)
                    rows = [choices(w,d[i],d[:i]+d[i+1:],a,gamma,
                                    H,W,cutoff,f[i],v[i],
                                    light if piv in (i,None) else 0)
                            for i in range(k)]
                    passed = combine(rows,m,H,light,budget)
                    if passed<INF:
                        if not detailed_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget,False):
                            continue
                        if W>=3 and not detailed_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget,True):
                            continue
                        return d,v,H,passed,budget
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
        auxiliary = {
            12:(312,), 13:(364,446), 14:(420,522),
            15:(486,603,710), 16:(557,691,812,934), 17:(634,785,923,1061),
            18:(716,885,1040,1193,1346),
        }.get(r,())
        if 0<=k-4<len(auxiliary):
            value = auxiliary[k-4]
            exclude(k,k*r,value-1)
            certified[k,k*r]=value
    return tests


if __name__ == '__main__':
    for order in range(3,19):
        cases=verify(order)
        print('verified',order,'row tests',cases,flush=True)
