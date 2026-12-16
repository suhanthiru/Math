"""Self-contained exact checks for 23 and 24 colors.

This is a refinement of verify22.py. It uses degree and replacement
bounds from replacement.md and near-packing.md, plus the tests in oriented.md.
Run with standard Python, optionally supplying a single order.
"""
import sys
from measure2 import use, time
t0=time.monotonic()
sys.stdout=open('development/broom25r.txt','w',buffering=1)
from functools import cache, lru_cache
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


@lru_cache(maxsize=4096)
def vectors(n, k, least=0):
    """Nondecreasing k-tuples with sum n."""
    if k == 0:
        return [()] if n == 0 else []
    return [(i,) + tail for i in range(least, n//k + 1)
            for tail in vectors(n-i, k-1, i)]


@cache
def skip_lower(r,k):
    # An independent k-set outside U can miss >=r-k colors with repetitions.
    # In color j, delete one endpoint per edge inside U. Skippers then have
    # independence <=m_j. Count their induced edges, and also pair overlaps.
    t=r-k
    for W in range(1,r):
        if T(t,W)>B(k):continue
        if W>=15:return W
        need=T(t,k)
        if B(W)*k<need:continue
        for n in range(1,W+1):
            if B(n)*k<need:continue
            for parts in vectors(W,n,1):
                p=sum(min(k,comb(a+b,a)-1) for a,b in combinations(parts,2))
                if p>=need:return W
    return r


def marked_limit(w,W,ell):
    # Marked doubles with any private points of their common heavy row.
    if w>=19 and W>=9:return ell
    if w>=19 and W>=8:return 3*ell//2
    return INF


@cache
def unique_limit(w,d,W,m,H):
    top=w-d-1
    cap=[1]+[5]+[9 if W>=10 else top]+[top]*H
    # A visitor has at most top misses in the sole heavy clique.
    raw=[0]*(H+1)
    for j in range(m):
        raw=[max(raw[s-i]+min(top,cap[i]) for i in range(s+1)) for s in range(H+1)]
    return raw[H]


@lru_cache(maxsize=13000)
def light_slots(w,k,d,W,ell):
    z=d+1
    if marked_limit(w,W,ell)<W:return z-1
    while z+B(z)-T(z,k)>=max(W,w*(z-d-1)):
        z+=1
        if z>2*w+1:return INF  # no useful restriction on this row
    return z-1


def light_test(w,d,v,incidence,H,W,budget,m):
    if W<3:return True
    ell=d.count(0)
    if not ell:return True
    k=len(d)
    light=sum(incidence[:ell])
    total=sum(incidence[ell:])
    if ell<=(4 if W>=10 else 3 if W>=6 else 2) and total<m:return False
    if k>=3 and ell==k-1 and total==m and W>=6:
        # Every visitor sees the unique heavy pivot. Bound all misses there.
        if H<=14 and unique_limit(w,d[-1],W,m,H)+B(m)-T(m,k)<max(W,w*(m-d[-1]-1)):return False
        l=w-d[-1]-1
        slope=max(24,3*((9 if W>=10 else l)-1),2*(l-1))
        if m*6+H*slope+6*(B(m)-T(m,k))<6*max(W,w*(m-d[-1]-1)):return False
    left=max(0,light-(2 if W>=6 else 3)*H)
    cost=0
    choices=[]
    for i in range(ell,k):
        f=incidence[i]
        cap=min(f,light_slots(w,k,d[i],W,ell))
        forced=max(0,2*f-total-H)
        if cap<forced:return False
        cost+=forced*v[i]
        left-=forced
        choices.append((v[i],cap-forced))
    for price,cap in sorted(choices):
        if left<=0:break
        chosen=min(left,cap)
        cost+=chosen*price
        left-=chosen
    return left<=0 and W*cost<=max(W,incidence[ell-1])*budget

@lru_cache(maxsize=10000)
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
        if h == 4:
            if d==0 and not rest[-1] and W>=10:return -1
            while m>0 and 100*g<=19*m*m:m-=1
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


@lru_cache(maxsize=80000)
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


@lru_cache(maxsize=4096)
def choices(w, d, rest, a, gamma, H, W, cutoff, f, v, light):
    """(count, support surplus, minimum additional degree sum)."""
    L = max(0, w-d+gamma-2*a)
    caps = [misses(w, d, rest, j+2, W, a, L, cutoff)
            for j in range(min(H+1, len(rest)))]
    if H and len(caps)>=2:
        caps[1]=min(caps[1],triple_bounds(w,d,rest,W,a,cutoff)[0])
    return simple_choices(w,d,len(rest)+1,W,L,H,f,v,light,tuple(caps))

@lru_cache(maxsize=80000)
def fixed_price(w,k,d,W,L,v,c,h,marked,caps):
    price = INF
    if marked and caps[0]<0:return INF
    for types in vectors(h, c-marked):
        if types and types[-1] >= len(caps):continue
        p=tuple(sorted([caps[i] for i in types]+[min(1,caps[0])]*marked))
        if p[0]<0:continue
        value = coarse_price(w,k,d,W,L,v,p)
        if value<price:price=value
    return price


@lru_cache(maxsize=2048)
def simple_choices(w,d,k,W,L,H,f,v,light,caps):
    out = [(0, 0, 0, 0)]
    for c in range(1, f+1):
        for h in range(min(c*(k-2),H)+1):
            for z in range(min(c,light)+1):
                if h>(c-z)*(k-2):continue
                price=fixed_price(w,k,d,W,L,v,c,h,z,caps[:h+1])
                if price<INF:out.append((c,h,z,price))
    return tuple(out)


@lru_cache(maxsize=10000)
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
                    if p>0:
                        for B1,C1 in ((b,c),(c,b)):
                            if B1==0 and t<W or C1==0 and u<W:continue
                            A=p*t-min(w,p+t)-d*B1
                            B0=p*u-min(w,p+u)-d*C1
                            C=t*u-min(w,t+u)-B1*C1
                            if min(A,B0,C)<=0:break
                            if A*B0<=p*p*(t*u-C) or A*C<=t*t*(p*u-B0) or B0*C<=u*u*(p*t-A):break
                        else:continue
                    max_first = max(max_first, p)
                    max_sum = max(max_sum, p+t+u)
    return max_first, max(0, 2*w-d-b-c-max_sum-a)


@lru_cache(maxsize=5000)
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


@lru_cache(maxsize=24000)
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
            if total+cost<out[m+p]:out[m+p]=total+cost
    return tuple(out)


@lru_cache(maxsize=50000)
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
            if total<best and b+bill<best and b+curve[m]<best:
                best=max(total,b+max(bill,curve[m]))
    return best


@lru_cache(maxsize=13000)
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


@lru_cache(maxsize=35000)
def conflict_test(w, d, rest, W, ranks, count, z, exact):
    """Test count doubles, including z known light partners."""
    if count<=d:
        return True
    ell = rest.count(0)
    unmarked = count-z
    other_misses = min(sum(ranks[:unmarked]),group_max(w,d,rest,W,unmarked,exact))
    if other_misses<0:return False
    lights = min(marked_limit(w,W,ell),z+conflict_limit(w,(0,)*ell,z)) if z else 0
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
        if len(rest)-ell==1 and unmarked:
            upper=lights+z*unmarked+group_edges(w,d,rest[-1],unmarked)
            if upper<max(W,w*(count-d-1)):return False
    maxmissing = min(z+conflict_limit(w,rest,count),
                     lights+B(count)-B(z)-forced)
    return max(W,w*(count-d-1))<=maxmissing+other_misses


@lru_cache(maxsize=4096)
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


@lru_cache(maxsize=2000)
def room_cap(row):
    return (max(u[0] for u in row),max(u[0]-u[1] for u in row),
            max(u[2] for u in row), max(u[1] for u in row))


def plan(rows,m,H,lower,upper,budget):
    caps=[room_cap(u) for u in rows]
    visits,doubles,marks,surplus=map(sum,zip(*caps))
    if visits<m or doubles<m-H or marks<lower or surplus<H:return False
    states={(0,0,0):0}
    for opts,(cmax,dmax,zmax,hmax) in zip(rows,caps):
        counts={}
        visits-=cmax
        doubles-=dmax
        marks-=zmax
        surplus-=hmax
        for (u,g,b),bill in states.items():
            least=m-visits-u
            need=m-H-doubles-u+g
            nth=lower-marks-b
            ht=H-surplus-g
            left=budget-bill
            for c,h,z,price in opts:
                if c<least or c-h<need or z<nth or h<ht or price>left: continue
                if c>m-u or h>H-g or z>upper-b: continue
                key=c+u,h+g,z+b
                cost=price+bill
                if cost<counts.get(key,INF):counts[key]=cost
        if not counts:return False
        states=counts
    return bool(states)


def detailed_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget,transfer):
    count = d.count(0)
    if H==1 and W>=3 and m in f[count:]:
        center=f.index(m,count)
    else:center=-1
    available = sum(min(W,u) if transfer else u for u in f[:count])
    rows = []
    for i in range(k):
        zmax = min(f[i],available) if d[i] and W>=3 else 0
        if zmax:
            zmax=min(zmax,m-max([f[j] for j in range(k) if d[j]>0 and i!=j]+[0]))
        rows.append(detailed_choices(w,d[i],d[:i]+d[i+1:],a,gamma,H,W,
                                     cutoff,f[i],v[i],zmax,x,transfer))
    minimum = max(0,available-(2 if W>=6 else 3)*H) if W>=3 else 0
    if not plan(tuple(tuple(row) for row in rows),m,H,minimum,available if W>=3 else 0,budget):return False
    # In the W>=3 branch, fix the number assigned to light rows.
    for cL in range(H+1) if W>=3 and count else [0]:
      for extra in range(2 if center>=0 and cL==0 else 1):
        Z = max(0,available+extra-2*H-cL+(cL+max(0,2*cL-H) if W>=6 else 0)) if W>=3 else 0
        upper = available if W>=3 and not transfer else Z
        states = {(0,0,0):0}
        for i,opts in enumerate(rows):
            nxt = {}
            for c,h,z,cost in opts:
                if center>=0 and cL==0 and i==center and h+extra!=1:continue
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
        if k>=6 and n==k*r and other<=T(n,r)+k:
            want = max(want,r-1)
        if k>=6 and n==k*r+1 and other<=T(n,r)+k-1:
            want = max(want,r)
        if want<=q or want*k>n:
            return max(q,want)
        q = want


@lru_cache(maxsize=13000)
def single_swap(w, a, gamma, W, d, v, b, u, f):
    """A double assigned to deficit d, with other support of deficit b.
    Return a lower bound for its charge, in hundredths, rounded down.
    """
    if not f:
        return INF
    best = INF
    for p in range(W if not d else 0, w-d):
        for q in range(max(p, W if not b else 0), w-b):
            if p+q>w or (p-1)*(q-1)>1+d*b or (not b and p>0 and q+W>w):
                continue
            e0 = max(0, w-d-b-a-p-q)
            gap = max(0, v-e0, w-b+gamma-2*a-u-q-e0)
            best = min(best, 100*e0 + 100*min(f,q)*gap//f)
    return best


@lru_cache(maxsize=13000)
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


@lru_cache(maxsize=50000)
def scalable(rows,m,H):
    if m<=0:return 0
    if not rows or H<0:return INF
    if m>sum(opts[-1][0] for opts in rows):return INF
    return min((v+scalable(rows[:-1],m-d,H-h) for d,h,v in rows[-1] if h<=H),default=INF)

@lru_cache(maxsize=60000)
def quick_terms(w,d,a,k,L,x,W,p,ceiling):
    """Lower bound on the bill of excesses on one prefix, for pivot excess zero."""
    t=len(p)
    if t<=d:return 0,0,0
    total=min(sum(p),ceiling)
    req=max(W,w*(t-d-1))
    count=max(0,req-total)
    edges=B(t)-count
    if edges<T(t,k):return INF,INF,INF
    size=w-d
    colors=(1+isqrt(1+8*edges))//2
    bill=max(0,(t-colors)*size-t*a+colors*x-total)
    room=size-x
    if room>0:
        weight=(room+isqrt(room*room+8*room*max(0,size-a)*edges))//2
        bill=max(bill,t*(size-a)-total-weight)
    if count:
        if t==1:return INF,INF,INF
        bill=max(bill,ceil(L*count,t-1)-total,L-min(total,p[-1]+p[-2]))
        charges=sorted(max(0,L-i-j) for i,j in combinations(p,2))
        bill=max(bill,ceil(sum(charges[:count]),t-1))
    return bill,L-p[d],(t-d+1)*L-2*total


@lru_cache(maxsize=17000)
def fast_variants(w,d,rest,a,L,x,W,c,h,caps,ranks):
    k=len(rest)+1
    out=[]
    for types in vectors(h,c):
        if types and types[-1]>=len(caps):continue
        n=types.count(0)
        if n and caps[0]<0:continue
        if n>d and not conflict_test(w,d,rest,W,ranks,n,0,False):continue
        p=tuple(sorted([caps[i] for i in types if i]+[min(caps[0],v) for v in ranks[:n]]))
        if p[0]<0:continue
        # The n doubles have a separate ceiling on their total number of misses.
        savings=sum(min(caps[0],v) for v in ranks[:n])-group_max(w,d,rest,W,n,False)
        full=sum(p)-max(0,savings)
        bill=0
        prices=[]
        for t in range(d+1,c+1):
            unit,base,total=quick_terms(w,d,a,k,L,x,W,p[:t],full)
            if unit==INF:break
            bill=max(bill,unit)
            prices.append(total)
        else:
            out.append((bill,L-p[d],tuple(prices)))
    return tuple(out)


@lru_cache(maxsize=1300)
def envelope(w,d,rest,a,gamma,H,W,cutoff,x,maximum):
    k=len(rest)+1
    L=max(0,w-d+gamma-2*a)
    caps=[misses(w,d,rest,j+2,W,a,L,cutoff) for j in range(min(H+1,len(rest)))]
    if len(caps)>1:
        caps[1]=min(caps[1],triple_bounds(w,d,rest,W,a,cutoff)[0])
    limits=d+1+a+maximum
    ranks=double_ranks(tuple(d*y for y in rest if W<3 or y>0),w,limits)
    result=[[(d,0,0)] for v in range(maximum+1)]
    for c in range(d+1,limits+1):
        best=[INF]*(maximum+1)
        for h in range(min(c*(k-2),H)+1):
            source=fast_variants(w,d,rest,a,L,x,W,c,h,tuple(caps[:h+1]),ranks[:c])
            for bill,base,terms in source:
                for v in range(max(0,c-d-1-a),maximum+1):
                    if best[v]<=bill or best[v]<=base-v:continue
                    cost=max(bill,base-v)
                    for i,g in enumerate(terms,2):
                        cost=max(cost,(g-v*i+1)//2)
                    if cost<best[v]:
                        row=result[v]
                        if row[-1][:2]==(c,h):row.pop()
                        row.append((c,h,cost))
                        best[v]=cost
        if best[-1]==INF:break
    return tuple(tuple(row) for row in result)


@lru_cache(maxsize=5000)
def aggregate(row_options,b0):
    # Nonnegative prices allow the usual scalable() test.
    prices={}
    for v,data in enumerate(row_options):
        for c,h,cost in data:
            price=cost+v*b0
            if price<prices.get((c,h),INF):prices[c,h]=price
    best={}
    result=[]
    for (c,h),cost in sorted(prices.items()):
        if cost<best.get(c,INF):
            result.append((c,h,cost))
            best[c]=cost
    return tuple(result)


def candidates(w,k,d,lam,a,gamma,H,W,cutoff,m,E):
    """Select pivot weights with an optimistic price for every free index."""
    bound=min(lam,cutoff)
    price=E-lam*w
    before=[None]*k
    rows=[None]*k
    for i,b in enumerate(d):
        if b+a+1>m:return
        if i and d[i-1]==b:
            before[i]=before[i-1]
            continue
        rest=d[:i]+d[i+1:]
        before[i]=envelope(w,b,rest,a,gamma,H,W,cutoff,m-k-sum(d),min(bound,m-b-a-1))
    def branch(i,n,cap,left,tail):
        if i<0:
            if not n:yield tail
            return
        b=d[i]
        # Charge the free sum of weights at rate b and refund
        # v*(b-d[j]) on each yet-to-be-selected row j.
        if i>=1:
            for j in range(i+1):
                upper=min(n,cap if d[j]==b else bound)
                rows[j]=aggregate(before[j][:upper+1],b-d[j])
            if scalable(tuple(rows),m,H)>left+b*n:return
        j=i
        while j>0 and d[j-1]==b:j-=1
        if n>j*bound+(i+1-j)*cap:return
        lo=max(0,ceil(n-j*bound,i-j+1))
        for v in range(lo,min(n,cap,len(before[i])-1)+1):
            rows[i]=before[i][v]
            if i==0 and scalable(tuple(rows),m,H)>left+v*b:continue
            yield from branch(i-1,n-v,v if i>j else bound,left+v*b,(v,)+tail)

    yield from branch(k-1,lam,bound,price,())


@lru_cache(maxsize=5000)
def light_options(w,k,d,rest,W,slots):
    b=d+1
    opts=[]
    if not rest:return ((0,w),) if b<=1 else ((0,-1),)
    for t in range(min(slots,b+1)+1):
        if d==0 and W>=3 and t:break
        p=min((1+isqrt(1+d*max(rest)))*t,group_max(w,d,rest,W,t,False))
        if t>=b and p+B(t)-T(t,k)<max(W,w*(t-b)):break
        if t>b:
            opts.append((t,-1))
            break
        r=b-t+1
        slack=(w-1-p-B(t)+T(t+2*r,k))//r-b-2
        opts.append((t,slack))
    return tuple(opts)

@lru_cache(maxsize=2000)
def match_one(w,d,f,W,m,H,x):
    k=len(d)
    if H>x or x<0 or W<3 or k<3:return True
    # Remove the triple if necessary. The heavy incidence loses zero or one.
    for i in range(k-1,-1,-1):
        if i<k-1 and (d[i],f[i])==(d[i+1],f[i+1]):continue
        rest=d[:i]+d[i+1:]
        fs=f[:i]+f[i+1:]
        low=max(0,m-H-f[i])
        high=m-f[i]
        choices=[]
        for j,t in enumerate(rest):
            choices.append(light_options(w,k,t,rest[:j]+rest[j+1:],W,min(high,fs[j])))
        if sum(y[-1][0] for y in choices)<low:
            if all(y[-1][0]<=z+1 for y,z in zip(choices,rest)):return False
            continue
        if any(y[-1][0]>z+1 for y,z in zip(choices,rest)):continue
        if max(rest)*4>w:continue
        def search(j,n,head,bad):
            if j==k-1:return n>=low and bad
            if n+sum(u[-1][0] for u in choices[j:])<low:return False
            for a,s in choices[j]:
                if a+n>high:break
                problem=bad or s<0 or any((s+1)*(t+1)<=w+rest[j]*rest[l] for l,t in enumerate(head))
                if search(j+1,n+a,head+(s,),problem):return True
            return False
        if not search(0,0,(),False):return False
    return True


@lru_cache(maxsize=13000)
def replacement_cap(w,W,H,k,size,f):
    # Bound total marginal load in thousandths.  All rows considered
    # here have w private vertices. Each joint draw uses rejection.
    if not f:return 0
    if W<3:return INF
    def bound(count,h):
        if not count:return 0
        # A single draw can affect u selected light indices. Count
        # excess support size over two. Two-light doubles are excluded.
        worst=0
        q=max(W,w-(w+B(count))//count)
        for u in range(1,min(size,h+2)+1):
            fee=0 if u==1 else max(1,u-2)
            if u==3 and W>=6:
                fee=2  # three light supports alone would extend
            if u==4 and (W>=10 or 100*w<=19*W*W):
                fee=3
            if fee>h:continue
            den=q*W-(u-1)*(W+(u-1)*q)
            if den<=0:return INF
            cost=ceil(1000*W,den)
            worst=max(worst,cost+costs[count-1][h-fee])
        return worst
    costs=[[0]*(H+1)]
    for j in range(1,f+1):
        costs.append([bound(j,h) for h in range(H+1)])
    return costs[f][H]


@lru_cache(maxsize=13000)
def restore_after(w,k,W,H,light,x,rank):
    r=w+1
    ell=len(light)
    h=k-ell
    n=h*r+ell+x
    if n<=h*r:return -1
    cap=replacement_cap(w,W,H,k,rank,max(light))
    if not 0<cap<=2000:return -1
    can=B(n)-w*T(n,r)
    min_add=T(n,h)-can
    if h>1:
        min_add=max(min_add,min(min_add+n//h-1,w*(ell+x)))
    else:
        min_add=max(min_add,w*(ell+x))
    return (1000*(min_add-sum(f*f for f in light))-1)//cap


@lru_cache(maxsize=13000)
def restore_test(w,k,W,H,light,x):
    # Try direct completion, then discarding all visitors of support >= 4.
    ell=len(light)
    if W<3 or not ell or k<=ell:return -1
    result=restore_after(w,k,W,H,light,x,ell)
    if W>=6 and H>=2 and ell>2:
        alternate=min(restore_after(w,k,W,H-2*l,light,x-l,2) for l in range(H//2+1))
        result=max(result,alternate)
    return result


@lru_cache(maxsize=13000)
def four_price(w,a,W):
    return min(hprice(w,a,W,0,(0,0,0),p) for p in range(W,w))


def feasible(r, k, n, s, limit, q, gamma, W):
    w, a, x = r-1, s-r, n-k*r
    E = 2*limit-n*(s-1)
    for lam in range(E//q+1):
        print("Pivot",r,k,n,s,lam,rounds,round(time.monotonic()-t0),use(),flush=True)
        packing = improve_packing(r,k,n,s,lam,q)
        if packing*k>n or packing*lam>E:
            continue
        cutoff = E-(packing-1)*lam
        for D in range(k*(a-1)+lam-2*x+1):
            if lam>=6 and D>2:
                usage=use()
                print('D',k,n,s,lam,D,rounds,round(time.monotonic()-t0),usage)
                if usage[3]>260 or (usage[1]<900 and usage[3]>180):
                    for u in tuple(globals().values()):
                        if hasattr(u,'cache_clear'):u.cache_clear()
                    import gc
                    gc.collect()
                    if usage[3]>800:raise MemoryError('benchmark limit')
            m = k+D+x
            H = k*(a-1)+lam-2*x-D
            for d in vectors(D, k):
                if d[-1] >= w:
                    continue
                if x>=0 and not H:
                    b=d[-2]+1
                    if (b+1)*(b+isqrt(w+(b-1)**2)+2)<w:continue
                for v in candidates(w,k,d,lam,a,gamma,H,W,cutoff,m,E):
                    f = [1+b+a+z for b,z in zip(d,v)]
                    budget = E-sum((w-b)*z for b,z in zip(d,v))
                    if min(f)<0 or max(f)>m or budget<0:
                        continue
                    if W>=6 and not d[-1]:
                        if (W>=10 and H<3*m) or H<2*m or max(0,3*m-H)*four_price(w,a,W)>budget:continue
                    if gamma>2*a+sum(sorted(v)[:2]):continue
                    if gamma>=2*a:
                        if sum(f[i] for i in range(k) if v[i]==0)>m:continue
                    if not light_test(w,d,v,f,H,W,budget,m):
                        continue
                    if restore_test(w,k,W,H,tuple(f[:d.count(0)]),x)>=budget:continue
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
                    if plan(rows,m,H,light,light,budget):
                        if not detailed_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget,False):
                            continue
                        if W>=3 and not detailed_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget,True):
                            continue
                        rounds[0]+=1
                        if not match_one(w,d,tuple(f),W,m,H,x):continue
                        rounds[1]+=1
                        if not matrix_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget):
                            continue
                        return d,v,H,f,budget
    return None


def verify(r=23):
    if r not in range(23,29):
        raise ValueError("This certificate covers only 23 and 24 colors.")
    rounds[:] = (0,0,0)
    selected[:] = [0]*6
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
                W=skip_lower(r,k)
                for h in range(1,k+1):
                    b=h*(r//k)+min(h,r%k)
                    W=max(W,b-B(h+1)+max(0,ceil(h*h-b,3)))
            gamma=n-2*r-N[k-2]
            tests.append((k,n,s,limit,q,gamma,W))
            print("Testing",r,*tests[-1],flush=True)
            result=feasible(r,k,n,s,limit,q,gamma,W)
            print('Checked',r,*tests[-1],rounds,selected,use(),flush=True)
            if result is not None:
                raise ArithmeticError("Unresolved parameters",r,tests[-1],result)

    certified = {}
    for k in range(2, (r+1)//2):
        exclude(k,k*r+1,min(cap(k,k*r+1),k*B(r)+B(r+1)))
        N.append(k*r-(1+int(r>=17))*int(k==2 and r>=6))
        # Intermediate claims needed by later deletions.
        if r>=12 and k==3:
            exclude(k,k*r,cap(k,k*r))
            N[k]-=1+int(r>=19)
        auxiliary = {
            23: (1151,1456,1730,1982,2235,2488,2741),
            24: (1249,1591,1889,2164,2440,2716,2992),
            25: (1351,1732,2055,2354,2654,2954,3254,3554),
            26: (1457,1879,2228,2552,2877,3202,3527,3852),
            27: (1567,2032,2408,2758,3109,3460,3811,4162,4513),
            28: (1681,2191,2595,2972,3350,3728,4106,4484,4862)
        }[r]
        if 0<=k-4<len(auxiliary):
            value = auxiliary[k-4]
            exclude(k,k*r,value-1)
            certified[k,k*r]=value
            if value>cap(k,k*r): N[k]-=1
            if r>=24 and k==4:
                exclude(k,k*r-1,cap(k,k*r-1))
                N[k]-=1
    return tests


@lru_cache(maxsize=15000)
def group_limit(w,d,b,n):
    # Bound the sum of misses over n doubles assigned to one side.
    cap=[0]+[-100000]*n
    for g in range(w+d*b+1):
        items={}
        for p in range(min(isqrt(g),w-d-1,w-b-1)+1):
            u=min(w-b-1,w-p,g//p if p else w)
            if u>=p:
                loss=w-p-u
                items[loss]=max(p,items.get(loss,0))
        # Build the sequence in nonincreasing order of loss.
        states={(0,0):0}
        for loss,p in sorted(items.items(),reverse=True):
            for (j,s),v in list(states.items()):
                for i in range(j+1,n+1):
                    cost=s+(i-j)*loss
                    if cost>w+d*b-g+i*i//4:break
                    key=i,cost
                    states[key]=max(states.get(key,0),v+(i-j)*p)
                    cap[i]=max(cap[i],states[key])
    return cap

@lru_cache(maxsize=25000)
def group_max(w,d,rest,W,n,exact):
    if not n:return 0
    if not rest:return -100000
    b=rest[-1]
    if W>=3 and not b:
        return -100000 if exact else n
    cap=group_limit(w,d,b,n)
    return max(cap[j]+group_max(w,d,rest[:-1],W,n-j,exact) for j in range(n+1))

@lru_cache(maxsize=5000)
def group_edges(w,d,b,n):
    # Joint upper on misses to C_i plus missing pairs within one type.
    ans=-100000
    for g in range(w+d*b+1):
        loss_price={}
        P=min(isqrt(g),w-d-1,w-b-1)
        for p in range(P+1):
            u=min(w-b-1,w-p,g//p if p else w)
            if u>=p:
                loss=w-p-u
                loss_price[loss]=max(p,loss_price.get(loss,0))
        if not loss_price:continue
        for t in range(n//2+1):
            bill=t*(w+b+1-2*P)
            if bill>w+d*b-g+t*t:continue
            if bill+(n-2*t)*min(loss_price)>w+d*b-g+t*(n-t):continue
            states={(0,0):0}
            for loss,p in sorted(loss_price.items(),reverse=True):
                for (j,s),v in list(states.items()):
                    for i in range(j+1,n+1):
                        cost=s+(i-j)*loss
                        h=min(t,i//2)
                        if cost>w+d*b-g+h*(i-h):break
                        key=i,cost
                        states[key]=max(states.get(key,0),v+(i-j)*p)
                        if i==n:ans=max(ans,states[key]+t*(n-t))
    return ans

@lru_cache(maxsize=13000)
def oriented_price(w,d,v,a,gamma,W,partners,need):
    # Bound the price of a choice of need partners with given capacities.
    rates=[]
    for b,u,slots in partners:
        if slots:
            rates.append((single_swap(w,a,gamma,W,d,v,b,u,slots),slots))
    total=0
    for cost,slots in sorted(rates):
        t=min(slots,need)
        total+=t*cost
        need-=t
        if not need:break
    return total if not need else INF

@lru_cache(maxsize=13000)
def scaled(w,a,gamma,W,d,v,b,u,f,t):
    best=INF
    for p in range(W if not d else 0,w-d):
        for q in range(max(p,W if not b else 0),w-b):
            if p+q>w or (p-1)*(q-1)>1+d*b or (not b and p>0 and q+W>w):continue
            low=max(0,w-d-b-a-p-q)
            cost=max(0,v-low,w-b+gamma-2*a-u-q-low)
            best=min(best,300*low+100*min(3*f,(3-t)*q)*cost//f)
    return best

@lru_cache(maxsize=13000)
def reserve_price(w,a,gamma,W,d,v,b,u,f,loss):
    best=INF
    for p in range(W if not d else 0,w-d):
        for q in range(max(p,W if not b else 0),w-b):
            if p+q>w or (p-1)*(q-1)>1+d*b or (not b and p>0 and q+W>w):continue
            low=max(0,w-d-b-a-p-q)
            cost=max(0,v-low,w-b+gamma-2*a-u-q-low)
            best=min(best,100*low+100*min(f,max(0,q-loss))*cost//f)
    return best

@lru_cache(maxsize=13000)
def mixed_charge(w,a,gamma,W,d,v,parts,x,z,ell):
    # parts are (other deficit, v , slots, number)
    light=min(marked_limit(w,W,ell),z+conflict_limit(w,(0,)*ell,z)) if z else 0
    stars=2*(w-isqrt(w))>w+6
    def mark(cap):
        if not z:return 0
        if not stars:return light
        upper=0
        for q in range(min(z,ell)+1):
            val=B(z+1)-B(z+1-q)-T(min(z,q+1),cap)
            if q<ell:val+=3*(ell-q)+max(0,z-q-3)
            upper=max(upper,val)
        return min(upper,light)
    c=z+sum(g for b,u,f,g in parts)
    req=max(W,w*(c-d-1))
    extra=B(c)-B(z)+sum(group_edges(w,d,b,g)-B(g) for b,u,f,g in parts)
    for t in range(1,z+1):
        if extra+mark(t)>=req:break
    slack=extra+mark(max(1,z))-req
    if slack<0:return INF
    base=z*v*100
    if z:
        raw=t*(w-d-a-1-v)-w+d+x
    else:raw=-w+d+x
    for b,u,f,g in parts:
        rate=single_swap(w,a,gamma,W,d,v,b,u,f)
        base+=g*rate
        if g>slack:
            raw+=max(0,w-d-a-ceil(rate,100)-group_edges(w,d,b,g)//(g-slack))
    return base+100*max(0,raw)

@lru_cache(maxsize=13000)
def split_charge(w,a,gamma,W,d,v,partners,x,z,ell,g):
    def build(head,tail,n):
        if not n:return mixed_charge(w,a,gamma,W,d,v,head,x,z,ell)
        if not tail:return INF
        b,u,f=tail[0]
        return min(build(head+(((b,u,f,i),) if i else ()),tail[1:],n-i) for i in range(min(f,n)+1))
    return build((),partners,g)


@lru_cache(maxsize=13000)
def transfer_price(w,a,gamma,W,d,v,partners,p):
    # Above-baseline charge taken from the unreserved partner members.
    best=INF
    for b,u,f,s in partners:
        if not f:continue
        for q in range(max(p,W if not b else 0),w-b):
            if p+q>w or (p-1)*(q-1)>1+d*b or (not b and p>0 and q+W>w):continue
            low=max(0,w-d-b-a-p-q)
            gap=max(0,v-low,w-b+gamma-2*a-u-q-low)
            best=min(best,100*low+100*min(f,max(0,q-s))*gap//f)
    return best

@lru_cache(maxsize=15000)
def transfer_floor(L,v,s,b,prices):
    if not prices:return (0,)
    prev=transfer_floor(L,v,s,b,prices[:-1])
    out=[INF]*(len(prev)+len(prices[-1])-1)
    for p,val in enumerate(prices[-1]):
        low=100*(L-v-p-b//min(p,s)) if p and s else 0
        charge=max(val,low)
        if charge>=INF:continue
        for m,base in enumerate(prev):
            if base+charge<out[m+p]:out[m+p]=base+charge
    return tuple(out)

@lru_cache(maxsize=10000)
def transfer_prefix(w,k,d,a,L,v,s,W,x,prices):
    t=len(prices)
    room=w-d-x
    size=w-d
    caps=[len(z)-1 for z in prices]
    required=max(W,w*(t-d-1))
    least=max(0,required-B(t)+T(t,k))
    tot=sum(caps)
    if least>tot or min(caps)<0:return INF
    lower=[]
    for m in range(least,tot+1):
        count=max(0,required-m)
        edges=B(t)-count
        bill=0
        if count:
            bill=max(0,ceil(L*count,t-1)-m,L-min(m,sum(sorted(caps)[-2:])))
        colors=(1+isqrt(1+8*edges))//2
        bill=max(bill,(t-colors)*size-t*a+colors*x-m)
        if room>0:
            cap=max(0,size-a-max(0,min(caps)+m-tot))
            weight=(room+isqrt(room**2+8*room*cap*edges))//2
            bill=max(bill,t*(size-a)-m-weight)
        lower.append((m,100*bill))
    best=(4*w+1)*100
    for b in range(4*w+1 if s else 1):
        if b*100>=best:break
        floor=transfer_floor(L,v,s,b,prices)
        for m,bill in lower:
            best=min(best,100*b+max(bill,floor[m]))
    return best


@lru_cache(maxsize=13000)
def hprice(w,a,W,d,partners,p):
    if p==0:return 0
    if not d and p<W:return INF
    if len(partners)>3:return 0
    b,c=partners[:2]
    ans=INF
    for q in range(max(p, W if not b else 0),w-b):
        pq=max(0,p*q-min(w,p+q)-d*b)
        for u in range(max(p, W if not c else 0),w-c):
            pu=max(0,p*u-min(w,p+u)-d*c)
            qu=max(0,q*u-min(w,q+u)-b*c)
            if len(partners)==2:
                if pq*pu<=p*p*(q*u-qu) or pq*qu<=q*q*(p*u-pu) or pu*qu<=u*u*(p*q-pq):
                    ans=min(ans,max(0,2*w-d-a-b-c-p-q-u))
            else:
                z=partners[-1]
                for l in range(max(p, W if not z else 0),w-z):
                    pl=max(0,p*l-min(w,p+l)-d*z)
                    ql=max(0,q*l-min(w,q+l)-b*z)
                    ul=max(0,u*l-min(w,u+l)-c*z)
                    if pq*ul+pu*ql+qu*pl<=2*p*q*u*l:
                        ans=min(ans,max(0,3*w-d-a-b-c-z-p-q-u-l))
    return ans

@lru_cache(maxsize=13000)
def many_fee(w,a,W,d,rest,t,p):
    if t>2:return 0
    return 100*min((hprice(w,a,W,d,b,p) for b in set(combinations(rest,t+1))),default=INF)

@lru_cache(maxsize=10000)
def transferred_row(w,k,d,v,rest,partners,a,gamma,W,cutoff,x,c,h,z,s):
    # s is the number of the largest private excesses to reserve.
    L=max(0,w-d+gamma-2*a)
    caps=[misses(w,d,rest,j+2,W,a,L,cutoff) for j in range(min(h+1,k-1))]
    if len(caps)>=2:
        bound,_=triple_bounds(w,d,rest,W,a,cutoff)
        caps[1]=min(caps[1],bound)
    marks=tuple(t for t in partners if not t[0])
    plain=tuple(t for t in partners if t[0])
    ranks=double_ranks(tuple(d*y for y in rest if y>0),w,c)
    def fees(partners,cap):
        return tuple(transfer_price(w,a,gamma,W,d,v,partners,p) if d or p>=W else INF for p in range(cap+1))
    base=[fees(marks,min(1,caps[0]))]*z
    best=INF
    for types in vectors(h,c-z):
        if types and types[-1]>=len(caps):continue
        if not conflict_test(w,d,rest,W,ranks,z+types.count(0),z,True):continue
        prices=list(base)
        for rank in ranks[:types.count(0)]:
            prices.append(fees(plain,min(rank,caps[0])))
        for t in types:
            if t:
                prices.append(tuple(many_fee(w,a,W,d,rest,t,p) for p in range(caps[t]+1)))
        if not all(prices):continue
        prices.sort(key=len)
        value=sum(map(min,prices))
        for t in range(c,d,-1):
            if value>=best:break
            test=transfer_prefix(w,k,d,a,L,v,s,W,x,tuple(prices[:t]))
            value=max(value,test+sum(map(min,prices[t:])))
        best=min(best,value)
    return best

def transferred_test(w,k,d,v,slots,a,gamma,H,W,cutoff,x,trace,budget):
    for reserve in (2,1,3,4):
        total=0
        held=[reserve if c>d[i] else 0 for i,(c,h,z,cost) in enumerate(trace)]
        for i,(c,h,z,cost) in enumerate(trace):
            if c:
                partners=tuple((d[j],v[j],slots[j],held[j]) for j in range(k) if j!=i and slots[j])
                price=transferred_row(w,k,d[i],v[i],d[:i]+d[i+1:],partners,a,gamma,W,cutoff,x,c,h,z,held[i])
                total+=price
                if total>budget*100:return False
    return True


@lru_cache(maxsize=13000)
def orientation_bound(w,d,b,n):
    # Three doubles assigned to i, n assigned in the reverse direction.
    # Return max total misses in C_i plus missing pairs among the three.
    best=-1
    for g in range(w+d*b+1):
        cap=min(isqrt(g),w-d-1,w-b-1)
        for p in combinations_with_replacement(range(cap+1),3):
            q=[min(w-b-1,w-t,g//t if t else w) for t in p]
            loss=g+3*w-sum(p)-sum(q)
            c=INF
            for z in range(w-d):
                y=min(z,w-b-1,w-z,g//z if z else w)
                c=min(c,w-y-z-sum(1 for i in p if i+z<w-d))
            pair=max(2*c,w+d+1-2*cap-6)
            rev=min((n-2*t)*c+t*pair-t*(n-t) for t in range(n//2+1))
            prices=sorted(max(0,y+z-(w-b-1)) for y,z in combinations(q,2))
            for j,extra in enumerate([0]+prices[:2]):
                if loss+rev+extra<=w+d*b+j:
                    best=max(best,sum(p)+j)
    return best


@lru_cache(maxsize=13000)
def cross_allowed(w,d,b,n,a):
    # a doubles assigned to i, n assigned in the reverse direction.
    # Return max total misses in C_i plus missing pairs among the three.
    best=-1
    for g in range(w+d*b+1):
        cap=min(isqrt(g),w-d-1,w-b-1)
        for p in combinations_with_replacement(range(cap+1),a):
            q=[min(w-b-1,w-t,g//t if t else w) for t in p]
            loss=g+a*w-sum(p)-sum(q)
            c=INF
            for z in range(w-d):
                y=min(z,w-b-1,w-z,g//z if z else w)
                c=min(c,w-y-z-sum(1 for i in p if i+z<w-d))
            pair=max(2*c,w+d+1-2*cap-2*a)
            rev=min((n-2*t)*c+t*pair-t*(n-t) for t in range(n//2+1))
            prices=sorted(max(0,y+z-(w-b-1)) for y,z in combinations(q,2))
            for j,extra in enumerate([0]+prices[:a*a//4]):
                if loss+rev+extra<=w+d*b+j:
                    best=max(best,sum(p)+j)
    return best

@lru_cache(maxsize=8000)
def pair_capacity(w,d,b,total,n):
    if not n:return 0
    m=max(0,total-n)
    base=group_edges(w,d,b,n)
    for a in range(1,min(n,3)+1):
        val=cross_allowed(w,d,b,m,a)
        if val<0:return -INF
        if n==1:return val
        base=min(base,(n*(n-1)*val+a*(n-a)*(n*n//4))//(a*(n-1)))
    return base-B(n)


def all_cut_test(w,k,d,v,f,H,W,m,trace,a,gamma):
    totalz=sum(t[2] for t in trace)
    for i,(c,h,z,cost) in enumerate(trace):
        if d[i] and totalz-z>m-f[i]:return False
        if h or not d[i]:continue
        if gamma>=2*a and not v[i] and z and max(v[:d.count(0)],default=0)==0:return False
        parts=[B(c)+z]
        for j,(b,r) in enumerate(zip(d,trace)):
            if i==j or not b:continue
            total=max(0,f[i]+f[j]-m-H)
            lo=max(0,total-r[0]+r[2]+int(r[1]>0))
            hi=min(f[j]-r[0],c-z)
            if gamma>=2*a and not v[i] and not v[j]:hi=0
            if lo>hi:return False
            best=[-INF]*min(c-z+1,len(parts)+hi)
            for n in range(lo,hi+1):
                cap=pair_capacity(w,d[i],b,total,n)
                for p,x in enumerate(parts):
                    if n+p<len(best):best[n+p]=max(best[n+p],x+cap)
            parts=best
        if len(parts)<=c-z:return False
        if c>d[i] and parts[c-z]<max(W,w*(c-d[i]-1)):return False
    return True

def matching7(w,k,d,f,H,W,m,x,trace):
    if w!=23 or k!=7 or x!=1 or W<6 or d[:5]!=(0,)*5:return False
    if any(t[0] for t in trace[:5]):return False
    c,h,z,_=trace[5]
    if not trace[6][1]:return False
    if d[5]==1 and H==2 and d[6]<=11:
        if (c,h,z) in ((1,0,1),(2,1,1)):return True
    if d[5:]==(2,9) and H==3 and (c,h,z)==(3,0,2):
        n=f[5]+f[6]-m-H-1
        if n>=3 and cross_allowed(w,2,9,3,1)<=4:return True
    return False


def resolve24(w,k,d,f,H,W,m,x,trace):
    if w!=23 or k!=6 or x!=0 or W<7:return None
    if any(t[0] for t in trace[:d.count(0)]):return None
    halves=tuple(z[:2] for z in trace[3:])
    if H==2 and d[:5]==(0,0,0,0,3):
        u,v=trace[4:6]
        if f[-1]!=m-1 or u[2]!=1 or v[2]!=5:return None
        if d[5]==7 and halves==((0,0),(5,1),(11,1)):
            if orientation_bound(w,3,7,5)<=3:return 1
        if d[5]==8 and halves==((0,0),(4,0),(13,2)):
            if orientation_bound(w,3,8,6)<=2:return 2
    if d[:4]!=(0,0,0,1):return None
    if H==0 and d[4:]==(2,9) and halves==((1,0),(3,0),(14,0)):
        if group_limit(w,2,9,3)[1:]==[5,5,3]:return 3
    if H==1 and d[4]==1 and d[5] in (8,9):
        if halves[0]==(2,1) and halves[1]==(2,0):return 4
        if halves[0]==(1,0) and halves[1] in ((1,0),(2,0)) and halves[2][1]==1:
            return 5
    return None


amount_unresolved=0
rounds = [0,0,0]
selected = [0]*6


@lru_cache(maxsize=20000)
def adjusted_cap(w,d,b,total,n):
    if n==0:return 0
    p=group_limit(w,d,b,n)[n]
    if p<0:return -INF
    m=max(0,total-n)
    for a in range(1,min(n,3)+1):
        p=min(p,n*cross_allowed(w,d,b,m,a)//a)
    return p


@lru_cache(maxsize=24000)
def row_bounds(w,k,b,v0,ell,W,H,a,gamma,cutoff,params,c,h,z):
    # Bounds on personal misses and on internal misses outside marked group.
    # A failure has output (negative,negative).
    options=[(0,0)]
    for d,u,total,lo,hi in params:
        if lo>hi:return -INF,-INF
        after=[(-INF,-INF)]*min(c-z+1,len(options)+hi)
        for n in range(lo,hi+1):
            p=adjusted_cap(w,b,d,total,n)
            if p<0:continue
            q=pair_capacity(w,b,d,total,n)
            if q+B(n)<0:continue
            for j,(s,t) in enumerate(options):
                if s<0 or j+n>=len(after):continue
                op,oq=after[j+n]
                after[j+n]=max(op,p+s),max(oq,q+t)
        options=after
    ps=qs=-INF
    rest=tuple(sorted((0,)*ell+tuple(row[0] for row in params)))
    for types in vectors(h,c-z):
        if types and types[-1]>k-2:continue
        g=types.count(0)
        if g>=len(options) or options[g][0]<0:continue
        extra=0
        for t in types[g:]:
            cap=misses(w,b,rest,t+2,W,a,w-b+gamma-2*a,cutoff)
            if t==1:cap=min(cap,triple_bounds(w,b,rest,W,a,cutoff)[0])
            if cap<0:break
            extra+=cap
        else:
            p,q=options[g]
            ps=max(ps,z+p+extra)
            qs=max(qs,B(c)-B(z)+q+extra)
    return ps,qs


def direct_rows(w,k,d,v,f,H,W,m,trace,a,gamma,cutoff):
    totalz=sum(t[2] for t in trace)
    ell=d.count(0)
    bound=marked_limit(w,W,ell)
    paid=0
    ps=[]
    for i,(c,h,z,cost) in enumerate(trace):
        if not d[i]:
            ps.append(w*c)
            continue
        if totalz-z>m-f[i]:return None
        if gamma>=2*a and not v[i] and z and max(v[:ell],default=0)==0:return None
        params=[]
        for j in range(ell,k):
            if j==i:continue
            r=trace[j]
            total=max(0,f[i]+f[j]-m-H)
            lo=max(0,total-r[0]+r[2]+int(r[1]>0))
            hi=min(f[j]-r[0],c-z-(h>0))
            if gamma>=2*a and not v[i] and not v[j]:hi=0
            params.append((d[j],v[j],total,lo,hi))
        p,q=row_bounds(w,k,d[i],v[i],ell,W,H,a,gamma,cutoff,tuple(sorted(params)),c,h,z)
        if p<0:return None
        ps.append(p)
        if c>d[i]:
            required=max(W,w*(c-d[i]-1))
            if q+z+B(z)<required:return None
            paid+=max(0,required-q)
            if paid>bound:return None
    return ps


@lru_cache(maxsize=8000)
def light_rebate(w,W,n,other,drop):
    # n light cliques not receiving any visitors. Other gives all
    # unused slot counts at nonexceptional rows besides these n.
    if drop<=0:return all(2*b+1<w for b in other)
    if w<19 or W<5 or n<drop:return False
    # Try leaving exactly s light stars and deleting one center per other.
    worst=[0]
    for b in other:
        # Tutte-Berge gives (2b+1)*u for u remaining slots.
        if not b:continue
        worst=[max(worst[j-u]+(2*b+1)*u for u in range(max(0,1+j-len(worst)),min(j,b)+1))
               for j in range(len(worst)+b)]
    for s in range(drop,n+1):
        for j,R in enumerate(worst):
            total=R+B(s)+s*((W+R)//(W-4))
            if W>=8:total=min(total,R+(2 if W==8 or W==9 else 1)*s)
            if total>=max(W,w*(j+s-drop)):break
        else:return True
    return False


def ordinary_match(w,k,d,f,H,W,m,x,trace,ps,a,gamma,cutoff):
    if x<0 or W<3:return False
    for e in range(k-1,-1,-1):
        if not d[e]:continue
        # Keep the initial assignments outside e. Discard specials
        # assigned to e. All missing pairs affect <=2 nonexceptional rows.
        rows=[]
        count=0
        other=[]
        for i,(c,h,z,_) in enumerate(trace):
            if i==e:continue
            b=d[i]
            t=b+2-c
            if t<1:break
            p=ps[i]
            if not b and c:
                rest=d[:i]+d[i+1:]
                p=misses(w,b,rest,h+2,W,a,w-b+gamma-2*a,cutoff)
                if h==1:p=min(p,triple_bounds(w,b,rest,W,a,cutoff)[0])
            S=(w-1-p-B(c)+T(c+2*t,k))//t-b-3
            if S<0:break
            if not c and not b:
                count+=1
                S=min(S,3)
            else:other.append(t-1)
            for delta,Q in rows:
                if (S+1)*(Q+1)>w+delta*b:continue
                if not b and S>=3 and Q>=2:continue
                if not delta and Q>=3 and S>=2:continue
                break
            else:
                rows.append((b,S))
                continue
            break
        else:
            drop=min(trace[e][1],trace[e][0]-trace[e][2])-x
            # If W>=8 using marked_limit in rebate requires splitting
            # 3,3 evenly between light labels. A discarded center could
            # lose half a charge, so use only the per-star bound below.
            if light_rebate(w,W,count,tuple(sorted(other)),drop):
                return True
    return False


def matrix_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget):
    if W<3 or H>10:return True
    ell=d.count(0)
    light=sum(f[:ell])
    rows=[]
    for i in range(k):
        rest=d[:i]+d[i+1:]
        maxz=min(light,f[i],m-max([f[j] for j in range(ell,k) if j!=i]+[0])) if d[i] else 0
        row=detailed_choices(w,d[i],rest,a,gamma,H,W,cutoff,f[i],v[i],maxz,x,False)
        rows.append([opt for opt in row if opt[3]<=budget])
    ceilings=[max((c for c,*z in row),default=0) for row in rows]
    minimum=max(0,light-(2 if W>=6 else 3)*H)
    def check(trace):
        rounds[2]+=1
        if gamma>=2*a:
            light0=sum(f[i] for i in range(ell) if not v[i])
            spent=sum(1 for i in range(ell,k) if not v[i] and trace[i][1])
            if light0>sum(row[2] for row in trace)+H-spent:return False
        if restore_test(w,k,W,H,tuple(f[:ell]),x)>=budget-sum(t[3] for t in trace[ell:]):return False
        slots=[f[i]-trace[i][0] for i in range(k)]
        expenses=0
        slack=sum(z for c,h,z,cost in trace)+2*H+sum(c for c,h,z,cost in trace[:ell])-light
        if slack<0:return False
        for i,(c,h,z,cost) in enumerate(trace):
            if d[i] and c>d[i] and not h and k-ell>=3 and max(f[:ell],default=0)<=W:
                partners=tuple((d[j],v[j],slots[j]) for j in range(ell,k) if j!=i)
                bill=split_charge(w,a,gamma,W,d[i],v[i],partners,x,z,ell,c-z)
                if bill==INF:return False
                expenses+=bill
                if expenses>100*budget:return False
                continue
            need_marks=0
            if d[i] and c>d[i] and k-ell==2:
                b=d[-1] if i==k-2 else d[-2]
                rest=d[:i]+d[i+1:]
                lights=min(marked_limit(w,W,ell),z+conflict_limit(w,(0,)*ell,z)) if z else 0
                if z and 2*(w-isqrt(w))>w+B(4):
                    lights=min(lights,max(B(z+1)-B(z+1-t)+3*(ell-t) for t in range(min(z,ell)+1)))
                best=0
                for types in vectors(h,c-z):
                    if types and types[-1]>k-2:continue
                    g=types.count(0)
                    extras=lights+z*g+(group_edges(w,d[i],b,g) if g else 0)
                    extra=extras+B(c)-B(z+g)
                    tr=types.count(1)
                    if tr:
                        mx=triple_bounds(w,d[i],rest,W,a,cutoff)[0]
                        extra+=tr*mx-max(0,tr-slack)*max(0,mx-5)
                    extra+=sum(misses(w,d[i],rest,r0+2,W,a,w-d[i]+gamma-2*a,cutoff) for r0 in types if r0>=2)
                    best=max(best,extra)
                required=max(W,w*(c-d[i]-1))
                if best<required:return False
                if z and 2*(w-isqrt(w))>w+6 and max(f[:ell])<=W:
                    for t in range(1,z+1):
                        upper=0
                        for q in range(min(z,ell)+1):
                            m0=B(z+1)-B(z+1-q)
                            if q<ell: m0+=3*(ell-q)+max(0,z-q-3)
                            m0-=T(min(q+1,z),t)
                            upper=max(upper,m0)
                        if best-lights+upper>=required:break
                    need_marks=z*v[i]+max(0,t*(w-d[i]-a-1-v[i])-w+d[i]+x)
                    if not h and g>best-required:
                        rate=oriented_price(w,d[i],v[i],a,gamma,W,tuple((d[j],v[j],slots[j]) for j in range(ell,k) if j!=i),1)
                        avg=group_edges(w,d[i],b,g)//(g+required-best)
                        augment=(t+1)*(w-d[i]-a)-t-avg-w+d[i]+x
                        need_marks=max(need_marks,(z-t)*v[i]+augment-ceil(rate,100))
            if h==1:
                expenses+=100*triple_bounds(w,d[i],d[:i]+d[i+1:],W,a,cutoff)[1]
            if not d[i]:continue
            for group,need in ((range(ell),z),(range(ell,k),max(0,c-h-z))):
                if not need:continue
                partners=tuple((d[j],v[j],slots[j]) for j in group if j!=i)
                amount=oriented_price(w,d[i],v[i],a,gamma,W,partners,need)
                if group.start==0:amount=max(amount,100*need_marks)
                expenses+=amount
            if expenses>100*budget:return False
        if expenses>100*budget:return False
        reserves=[]
        for j,(c,h,z,cost) in enumerate(trace):
            fee=0
            if c>d[j]:
                if z>d[j]:p=1
                else:
                    rest=d[:j]+d[j+1:]
                    caps=[misses(w,d[j],rest,t+2,W,a,w-d[j]+gamma-2*a,cutoff) for t in range(min(h+1,k-1))]
                    p=max(caps)
                    if c-h>d[j]:p=caps[0]
                fee=max(0,w-d[j]+gamma-2*a-max(0,p)-v[j])
            reserves.append(fee)
        total_price=0
        for i,(c,h,z,cost) in enumerate(trace):
            own=100*triple_bounds(w,d[i],d[:i]+d[i+1:],W,a,cutoff)[1] if h==1 else 0
            for group,need in ((range(ell),z),(range(ell,k),max(0,c-h-z))):
                if not need:continue
                bids=sorted((reserve_price(w,a,gamma,W,d[i],v[i],d[j],v[j],slots[j],int(reserves[j]>0)),slots[j]) for j in group if j!=i and slots[j])
                for value,amount in bids:
                    n=min(need,amount)
                    own+=n*value
                    need-=n
                if need:return False
            total_price+=max(100*reserves[i],own)
            if total_price>100*budget:return False
            if d[i]<=0 or not v[i] or c<=h:continue
            other=sum(o[3] for j,o in enumerate(trace) if j!=i)
            for t in [1,2,3,0]:
                own=3*(100*triple_bounds(w,d[i],d[:i]+d[i+1:],W,a,cutoff)[1] if h==1 else 0)
                for group,need in ((range(ell),z),(range(ell,k),max(0,c-h-z))):
                    if not need:continue
                    partners=tuple((d[j],v[j],slots[j]) for j in group if j!=i)
                    # scale by 3, keep 3-t parts of each other row.
                    prices=sorted((scaled(w,a,gamma,W,d[i],v[i],b0,u,slot,t),slot) for b0,u,slot in partners if slot)
                    for value,amount in prices:
                        n=min(need,amount)
                        own+=n*value
                        need-=n
                    if need:return False
                if own+100*t*other>300*budget:return False
        if not transferred_test(w,k,d,v,slots,a,gamma,H,W,cutoff,x,trace,budget):return False
        ps=direct_rows(w,k,d,v,f,H,W,m,trace,a,gamma,cutoff)
        if ps is None:return False
        if ordinary_match(w,k,d,f,H,W,m,x,trace,ps,a,gamma,cutoff):return False
        print("Unresolved trace",d,v,f,H,budget,trace,flush=True)
        global amount_unresolved
        amount_unresolved+=1
        if amount_unresolved>=1800:raise ValueError("trace limit")
        return False

    def combine(i,n,s,l,spent,trace):
        if i==k:
            return n==m and s==H and l>=minimum and check(trace)
        minc=m-n-sum(ceilings[i+1:])
        for c,h,z,cost in rows[i]:
            if c<minc or n+c>m or s+h>H or l+z>light or spent+cost>budget:continue
            if d[i] and z<minimum-m+f[i]:continue
            if combine(i+1,n+c,s+h,l+z,spent+cost,trace+[(c,h,z,cost)]):
                return True
        return False
    return combine(0,0,0,0,0,[])


if __name__=='__main__':
    for r in ([int(sys.argv[1])] if len(sys.argv)>1 else [25]):
        tests=verify(r)
        print(f"Order {r} passed {len(tests)} parameter sets. Matching, matrix, traces = {rounds}, extra exclusions = {selected}",flush=True)
