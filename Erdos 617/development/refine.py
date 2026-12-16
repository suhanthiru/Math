"""Second-stage price tests, for use only after the simple row calculation."""
from analyze import *
from collections import Counter

@cache
def maxmissing(w,partners,n):
    if n<2:return 0
    separate=0
    nu=0
    def eg(m):
        return min(B(n),max(B(2*m+1),B(n)-B(n-m))) if 2*m<n else B(n)
    for d in partners:
        L=w-d
        if len(partners)>1:L-=isqrt(w+d*max(partners))
        m=0
        for t in range(1,n//2+1):
            if t*L>w*(d+1)-2*t*d+B(2*t):break
            m=t
        nu+=m
        separate+=eg(m)
    ans=min(eg(nu),separate)
    if nu==len(partners) and all(d==0 for d in partners) and n>=4:
        ans=min(ans,max(B(n)-B(n-i)+3*(nu-i) for i in range(min(n,nu)+1)))
    return ans

@cache
def doublecost(w,a,gamma,W,d,v,b,u,f):
    # Minimum price e_x plus 1/f of the above-baseline cost in C_b.
    if not f: return (INF,1)
    price=INF
    for p in range(W if d==0 else 0,w-d):
        for q in range(max(p,W if b==0 else 0),w-b):
            if p+q>w or (p-1)*(q-1)>1+d*b:continue
            e=max(0,w-d-b-a-p-q)
            extra=max(0,v-e,w-b+gamma-2*a-u-q-e)
            price=min(price,e*f+min(f,q)*extra)
    return (price,f)

def swaptest(r,k,n,s,limit,q,gamma,W,d,v,H,lo,budget):
    w=r-1;a=s-r;m=k+sum(d)+n-k*r
    f=[1+x+a+y for x,y in zip(d,v)]
    cutoff=2*limit-n*(s-1)-(q-1)*sum(v)
    # Conservative lower floor. Keeping only double charges.
    state={0:0}
    for i in range(k):
        price=min((100*e//g for j in range(k) if j!=i
                   for e,g in [doublecost(w,a,gamma,W,d[i],v[i],d[j],v[j],f[j])]),default=INF)
        rest=d[:i]+d[i+1:]
        L=max(0,w-d[i]+gamma-2*a)
        cap=misses(w,d[i],rest,2,W,a,L,cutoff)
        options=[0]
        if cap>=0:
            for c in range(1,f[i]+1):
                if c>d[i] and max(W,w*(c-d[i]-1))>c*cap+B(c)-T(c,k):break
                options.append(c*price)
        state={n0:min([state.get(n0-c,INF)+val for c,val in enumerate(options)])
                for n0 in range(min(m,max(state)+len(options)-1)+1)}
    return state.get(max(0,m-H),INF),100*budget

@cache
def triple(w,d,rest,W,a,cutoff):
    mcap,msum=-1,-INF
    t,u=rest[-2:]
    for p in range(W if d==0 else 0,w-d):
        for q in range(p,w):
            for z in range(q,w):
                for b,c in {(t,u),(u,t)}:
                    if z>=w or q>=w:continue
                    costs=[min(w,p+q)+d*b,min(w,p+z)+d*c,min(w,q+z)+b*c]
                    if p*q*z>z*costs[0]+q*costs[1]+p*costs[2]:continue
                    if 2*w-d-b-c-p-q-z>a+cutoff:continue
                    mcap=max(mcap,p);msum=max(msum,p+q+z)
    return mcap,max(0,2*w-d-t-u-msum-a)

@cache
def price_table(L,v,b,p,z):
    # For each possible sum of misses, a lower bound on required visitor energy.
    if not p:
        return [0]
    costs=price_table(L,v,b,p[:-1],min(z,len(p)-1))
    minimum=v if len(p)<=z else 0
    out=[INF]*(len(costs)+p[-1])
    for i,z in enumerate(costs):
        out[i]=min(out[i],z+minimum)
        for t in range(1,p[-1]+1):
            out[i+t]=min(out[i+t],z+max(minimum,L-v-t-b//t))
    return out

@cache
def prefix(w,k,d,L,v,W,p,z,a,shift):
    c=len(p)
    req=max(W,w*(c-d-1))
    tmin=max(0,req-B(c)+T(c,k))
    if tmin>sum(p):
        return INF
    cost=INF
    for b in range(min(81,4*w+1)):
        if b>=cost:break
        for m,expense in enumerate(price_table(L,v,b,p,z)):
            if m<tmin:continue
            val=expense
            if c>1:
                val=max(val,ceil(L*(req-m),c-1)-m)
            # If any visitor pair is missing it pays the intersection price.
            if m<req:
                val=max(val,L-min(m,sum(sorted(p)[-2:])))
            edges=min(B(c),B(c)+m-req)
            colors=(1+isqrt(1+8*edges))//2
            val=max(val,(c-colors)*(w-d)-c*a+colors*shift-m)
            cap=max(0,w-d-a-max(0,min(p)+m-sum(p)))
            room=w-d-shift
            if room>0:
                wsum=2*cap*edges-min(cap,v)*max(0,edges-B(c-z))
                weight=(room+isqrt(room*room+4*room*wsum))//2
                val=max(val,(w-d-a)*c-m-weight)
            val=max(val,ceil((c-d+1)*(L-v),2)-m-b)
            cost=min(cost,val+b)
    return min(4*w+1,81,cost)

@cache
def refine_row(w,k,d,L,v,W,caps,z,h,c,markcharge,a,shift,doublebounds):
    if c<=d:return 0
    price=INF
    for types in vectors(h,c-z):
        if types and types[-1]>=len(caps):continue
        num=types.count(0)
        p=tuple([min(1,caps[0])]*z+sorted([caps[i] for i in types if i]+
                       [min(caps[0],a0) for a0 in doublebounds[:num]]))
        if min(p)<0: continue
        val=0
        for t in range(c,d,-1):
            val=max(val,prefix(w,k,d,L,v,W,p[:t],min(t,z) if markcharge else 0,a,shift))
            if val>=price:break
        price=min(price,val)
    return price

@cache
def options(w,d,rest,a,gamma,H,W,cutoff,f,v,zlimit,markcharge,shift):
    out=[]
    k=len(rest)+1
    L=max(0,w-d+gamma-2*a)
    caps=tuple(misses(w,d,rest,j+2,W,a,L,cutoff)
               for j in range(min(H+1,k-1)))
    if H and k>=3:
        tcap,charge=triple(w,d,rest,W,a,cutoff)
        caps=(caps[0],min(tcap,caps[1]))+caps[2:]
    else:charge=0
    raw=[1]*f
    for y in rest:
        if W>=3 and not y:continue
        cap=1+isqrt(1+d*y)
        for t in range(1,f+1):
            while cap>=t and (t-1)*w>d*y+2*t*cap-cap*cap+B(t):
                cap-=1
            if cap<=1:break
            raw.append(cap)
    doublebounds=tuple(sorted(raw,reverse=True)[:f])
    for c,h,z,cost in choices(w,d,rest,a,gamma,H,W,cutoff,f,v,zlimit):
        t=max(z,c-h)
        # On the whole row C_i with z light doubles, each light
        # conflict graph is a star or a triangle. The star centers
        # among visitors lose at most z, z-1, ... pairs in sequence,
        # then all centers in C_i together lose at most the remaining z.
        ell=rest.count(0)
        lightpairs=maxmissing(w,(0,)*ell,z)
        if z and w>2*(2+1+isqrt(w)):
            lightpairs=min(lightpairs,max(B(z+1)-B(z+1-i)+3*(ell-i)
                            for i in range(min(ell,z)+1))-z)
        if z>d and max(W,w*(z-d-1))>z+lightpairs:continue
        extras=sum(doublebounds[:t-z])
        # In the direct pass every light-heavy double is marked. All
        # remaining doubles at this heavy row have both supports heavy.
        rem=0
        if W>=3 and d and not markcharge:
            if not rest[-1] and t>z:continue
            rem=T(t-z,k-rest.count(0))
        pairs=min(maxmissing(w,rest,t),lightpairs+B(t)-B(z)-rem)
        if t>d and max(W,w*(t-d-1))>z+extras+pairs:continue
        if c>d and max(W,w*(c-d-1))>z+extras+(c-t)*max(caps)+pairs+B(c)-B(t):continue
        cost=max(cost,refine_row(w,k,d,L,v,W,caps,z,h,c,markcharge,a,shift,doublebounds))
        if markcharge:
            cost=max(cost,z*v) if d else 0
        if charge and not d and W>=3:cost=max(cost,charge*(2*c-h))
        if cost<INF:
            out.append((c,h,z,cost))
    return out

def test(r,k,n,s,limit,q,gamma,W,d,v,H,lo,budget,second=False):
    if not second:
        low,high=swaptest(r,k,n,s,limit,q,gamma,W,d,v,H,lo,budget)
        if low>high:return None
    w, a, x = r-1, s-r, n-k*r
    E=2*limit-n*(s-1)
    m=k+sum(d)+x
    cutoff=E-(q-1)*sum(v)
    f=[1+b+a+z for b,z in zip(d,v)]
    FL=sum(f[:d.count(0)])
    light=max(0,FL-3*H) if W>=3 else 0
    rows=[]
    charge=W>=3 and second
    if charge:FL=sum(min(W,z) for z in f[:d.count(0)])
    for i in range(k):
        rest=d[:i]+d[i+1:]
        rows.append(options(w,d[i],rest,a,gamma,H,W,cutoff,f[i],v[i],min(f[i],FL) if W>=3 and d[i] else 0,charge,x))
    for cL in range(H+1) if W>=3 else [None]:
        mark=max(0,FL-2*H-cL) if W>=3 else 0
        maxmark=FL if W>=3 and not charge else mark
        states={(0,0,0):(0,())}
        for i in range(k):
            new={}
            for c,h,z,cost in rows[i]:
                if z<mark-m+f[i] and d[i]:continue
                for (num,H0,Z),(spent,trace) in states.items():
                    key=num+c,H0+h,Z+z
                    if num+c>m or H0+h>H or Z+z>maxmark or spent+cost>budget:continue
                    if cL is not None and i==d.count(0)-1 and num+c!=cL:continue
                    if key not in new or new[key][0]>spent+cost:
                        new[key]=spent+cost,trace+((c,h,z,cost),)
            states=new
        for tm in range(mark,maxmark+1):
            if (m,H,tm) not in states: continue
            if not charge and W>=3:
                return test(r,k,n,s,limit,q,gamma,W,d,v,H,lo,budget,True)
            return states[m,H,tm]
    return None

def scan(*args,show=3):
    count=0
    cases=[]
    r,k,n,s,limit,q,gamma,W=args
    for item in feasible(*args):
        d,v,H,lo,budget=item
        q2=q
        while True:
            surplus=(B(n)-ceil(n*(s-1)+q2*sum(v),2))//(r-1)-T(n,r)
            q3=max(q2,r if n==k*r and surplus<k-1 else 0,ceil((3*k-2)*n-2*k*(k-1)*r-2*(T(n,r)+surplus),k))
            if q3==q2:break
            q2=q3
        if q2*sum(v)>2*limit-n*(s-1):continue
        u=test(r,k,n,s,limit,q2,gamma,W,*item)
        if u is not None:
            if len(cases)<show:print(item,u,flush=True)
            cases.append((item,u))
        count+=1
    print(args,count,len(cases),Counter((sum(v),d,H) for (d,v,H,*_),_ in cases).most_common(10),flush=True)
    return cases

if __name__=='__main__':
    scan(16,5,80,17,690,14,1,4)
