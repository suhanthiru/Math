from analyze import *

@cache
def swaplower(w,d,v,u,a,W,extra):
    """Mandatory excess for a double assigned to d, against partner u."""
    for e in range(v):
        for p in range(0,1+min(w-d-1,w//2,1+isqrt(1+d*u))):
            if not d and p<W:continue
            q=max(p,w-d-u-a-e-p,W if not u else 0)
            if q>w-u-1 or q+p>w or (p-1)*(q-1)>1+d*u:continue
            if (v-e)*q<=extra:
                return e
    return v

def test(r,k,n,s,limit,q,gamma,W,d,v,H,lo,budget):
    w, a, x = r-1, s-r, n-k*r
    E=2*limit-n*(s-1)
    m=k+sum(d)+x
    cutoff=E-(q-1)*sum(v)
    f=[1+b+a+z for b,z in zip(d,v)]
    light=max(0,sum(f[:d.count(0)])-3*H) if W>=3 else 0
    rows=[]
    for i in range(k):
        rest=d[:i]+d[i+1:]
        rows.append(choices(w,d[i],rest,a,gamma,H,W,cutoff,f[i],v[i],light))
    # Compute independent lower bounds on the excess spent on visitors,
    # and on the total spent after charging the original members. 
    for extra in range(budget+1):
        states={(0,0,0):[(0,0,())]}
        for i in range(k):
            rest=d[:i]+d[i+1:]
            low=min(swaplower(w,d[i],v[i],u,a,W,extra) for u in set(rest))
            ml=swaplower(w,d[i],v[i],0,a,W,extra)
            nxt={}
            for c,h,z,cost in rows[i]:
                if cost>budget:continue
                L=w-d[i]+gamma-2*a
                cap=misses(w,d[i],rest,2,W,a,L,cutoff)
                t=max(z,c-h)
                p=[1]*z+[cap]*(t-z)
                need=w*(t-d[i]-1)-sum(p)
                pairs=0
                if need>0 and t>1:
                    price=sorted(max(0,L-x-y) for x,y in combinations(p,2))
                    pairs=ceil(sum(price[:need]),t-1)
                pay=max(pairs,z*ml+(t-z)*low,cost-extra)
                for (count,sur,bil),values in states.items():
                    key=(count+c,sur+h,bil+z)
                    if count+c>m or sur+h>H or bil+z>light:continue
                    lst=nxt.setdefault(key,[])
                    for phi,tau,parts in values:
                        P=phi+pay
                        T0=tau+max(cost,pay)
                        if P>budget-extra or T0>budget:continue
                        if any(a0<=P and b0<=T0 for a0,b0,_ in lst):continue
                        lst.append((P,T0,parts+((c,h,z,pay,cost),)))
            states={K:V for K,V in nxt.items() if V}
        if states.get((m,H,light)):
            return extra,states[m,H,light][0]
    return None

def scan(*args):
    count=0
    for item in feasible(*args):
        u=test(*args,*item)
        if u is not None:
            count+=1
            if count<=12:print(item,u)
    print(count)

if __name__=='__main__':
    scan(15,5,75,16,604,13,1,3)
