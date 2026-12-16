"""Exploratory integer recurrence for minimal overfull graphs."""
from functools import cache
from math import isqrt

INF = 10**12

def b(n):
    return n*(n-1)//2

def turan(n,k):
    if not k:
        return INF if n else 0
    q,x = divmod(n,k)
    return k*b(q) + x*q

@cache
def partitions(total,k,low=0):
    if k==1:
        return [(total,)] if total>=low else []
    return [p+(d,) for d in range(low,total//k+1) for p in partitions(total-d,k-1,d)]

def ceildiv(a,b):
    return -(-a//b)

@cache
def distributions(ds,ms,t):
    if not ds:
        return [()] if not t else []
    out=[]
    for c in range(max(0,t-sum(ms[1:])),min(t,ms[0])+1):
        for p in distributions(ds[1:],ms[1:],t-c):
            if not p or ds[1]!=ds[0] or p[0]<=c:
                out.append((c,)+p)
    return out

@cache
def receiving(r,d,c,p,hmax):
    # Upper bound for sum of contacts + d per pair.
    w=r-1
    ans=[0]
    for h in range(1,hmax+1):
        credit=min([h*w]+[w*(1+d-t)+t*p+b(t+2*h)-d*h for t in range(c+1)])
        for u in range(1,h):
            credit=min(credit,ans[u]*h//u)
        ans.append(credit)
    return ans

@cache
def compatible(r,ds,cvec,ps):
    w=r-1
    pairs=sum(c>d for c,d in zip(cvec,ds))
    if pairs==0:
        return True
    single=sum(c>d and (c<2 or b(c)<w*(c-d-1)) for c,d in zip(cvec,ds))
    budgets=[receiving(r,d,c,p,pairs-(c>d)) for d,c,p in zip(ds,cvec,ps)]
    # At most two recipient rows per pair, one when a cell member is used.
    for price in (0,w//4,w//2,3*w//4,w):
        if sum(max(v-price*h for h,v in enumerate(row)) for row in budgets)<pairs*w-price*(2*pairs-single):
            return False
    if sum(max(h for h,v in enumerate(row) if v>=h*w) for row in budgets)<single:
        return False
    return True

@cache
def miss_price(w,d,others,h,p,Wmin=1):
    # All rows in support have at least p misses, with equality here.
    # Return a lower bound on the closed degree minus r.
    if p==0:
        return w-d+h-1-w
    if h==2:
        lower=INF
        for u in set(others):
            q=min(w-u-1,w-p)
            if not u:
                if p>=2 and Wmin>2:
                    continue
                q=min(q,w-Wmin)
                if q<Wmin:
                    continue
            if p>=2:
                q=min(q,1+(1+d*u)//(p-1))
            if q>=p:
                lower=min(lower,w-d-u-p-q)
        return lower
    B=sum(others[:h-1])
    g=w+max(d*others[0],others[0]*others[1])
    if p*p>g*b(h):
        return INF
    if h==3:
        # Let p <= q <= t be the three missed list sizes.
        # Covering their product by the three cuts requires p*q*t <= g*(p+q+t).
        best=0
        for q in range(p,w):
            t=w-1
            if p*q>g:
                t=min(t,g*(p+q)//(p*q-g))
            if t>=q:
                best=max(best,q+t)
        if not best:
            return INF
        return max(h-1,2*w-B-best)-d-p
    return h-1-d-p

@cache
def filled_price(w,d,others,a,gamma,H,over,Wmin):
    # For c=d+1+over assigned vertices, bound the excess spent on
    # the row and its arrivals, above minimum degree.
    size=w-d
    c=d+1+over
    if c<1:
        return 0
    need=max(0,w*over-b(c))
    base=max(0,size+gamma-2*a)
    best=INF
    choices=[]
    for h in range(2,min(len(others)+1,H+2)+1):
        for p in range(Wmin if not d else 0,size):
            price=miss_price(w,d,others,h,p,Wmin)
            if price<INF:
                choices.append((h-2,p,max(0,price-a)))
    if not choices or sum(max((p for j,p,_ in choices if j<=H//i),default=-INF) for i in range(1,c+1))<need:
        return INF
    for e in range(base+1):
        # e bounds the extra degrees of original row members.
        # Visitors missing a row member must pay the common-neighbor bound.
        row={}
        for j,p,v in choices:
            if p>0:
                v=max(v,base-p-e//p)
            elif d==0:
                v=max(v,(base+1)//2)
            key=j,min(p,need)
            row[key]=min(row.get(key,INF),v)
        items=[(j,p,v) for (j,p),v in row.items()]
        # Relax via supporting affine lower bounds on price.
        cost=0
        for slope,discount in ((0,0),(0,1),(0,2),(0,4),(0,8),(0,w),(1,0),(1,2),(1,4),(1,w),(2,1),(2,5),(2,w),(4,1),(4,8),(w,0),(w,w)):
            intercept=min(v-p*slope+j*discount for j,p,v in items)
            cost=max(cost,intercept*c+slope*need-discount*H)
        if need==0 and not over:
            # Either some visitor misses a member or two complete visitors miss each other.
            cost=max(cost,min([base]+[max(v,base-p-e//p) for j,p,v in choices if p and j<=H]))
        best=min(best,e+cost)
    return min(best,base+1)

@cache
def schedule(w,d,others,a,gamma,H,Wmin,m,ceiling):
    s=w-d
    L=max(0,s+gamma-2*a)
    mx=[-INF]*(H+1)
    charges=[L]*(H+1)
    for j in range(min(H,len(others)-1)+1):
        for p in range(Wmin if not d else 0,s):
            price=miss_price(w,d,others,j+2,p,Wmin)
            if price-a<=ceiling and (not p or L-p<=2*ceiling):
                mx[j]=max(mx[j],p)
                if p:
                    charges[j]=min(charges[j],max(price-a,L-p))
    for j in range(1,H+1):
        mx[j]=max(mx[j],mx[j-1])
        charges[j]=min(charges[j],charges[j-1])
    vals=[0]
    top=0
    for c in range(1,m+1):
        top+=mx[H//c]
        if top<0:
            break
        if c<=d:
            vals.append(0)
            continue
        miss=max(Wmin,w*(c-d-1))
        if top+b(c)-turan(c,len(others)+1)<miss:
            break
        # For a cover of size >= c-d, assigning weights e_y+p_y to
        # visitors and e_z to members gives pair sum at least L.
        # Subtract a baseline v from members, and reduce L by v.
        u=c-d
        val=max(charges[H//u],ceildiv(2*(L*miss-(L+c-1)*top),2*(c-1)) if c>=2 else 0)
        # Sum of weights after subtracting v >= (u+1)(L-v)/2.
        # E' includes v, so (u+1) E'/2 >= (u+1)*L/2 - top.
        val=max(val,L-2*top//(u+1),ceildiv((u+1)*L-(u-1)*ceiling,2)-top)
        vals.append(max(vals[-1],val))
    return vals

def can_schedule(r,ds,a,gamma,H,Wmin,m,budget,ceiling):
    w=r-1
    costs=[0]
    for i,d in enumerate(ds):
        vals=schedule(w,d,ds[:i]+ds[i+1:],a,gamma,H,Wmin,m,ceiling)
        new=[INF]*min(m+1,len(vals)+len(costs)-1)
        for j,prev in enumerate(costs):
            if prev<=budget:
                for u,v in enumerate(vals[:m+1-j]):
                    if prev+v>budget:
                        break
                    new[j+u]=min(new[j+u],prev+v)
        costs=new
    if len(costs)<=m or costs[m]>budget:
        return False
    if H==0:
        return True
    # Use the total number of support incidences beyond two per outsider.
    states={(0,0):0}
    for i,d in enumerate(ds):
        others=ds[:i]+ds[i+1:]
        opts=[(0,0,0)]
        for h in range(H+1):
            vals=schedule(w,d,others,a,gamma,h,Wmin,m,ceiling)
            for c,v in enumerate(vals):
                if c and v<=budget:
                    opts.append((c,h,v))
        nxt={}
        for (used,j),prev in states.items():
            for c,h,v in opts:
                if used+c<=m and h+j<=H and prev+v<=budget:
                    key=used+c,h+j
                    nxt[key]=min(nxt.get(key,INF),prev+v)
        states=nxt
    return any(u==m for u,j in states)

@cache
def double_row(w,d,p,a,gamma,Wmin,count,light):
    # A particular set of assigned doubles, of which light have at most
    # one miss. Bound cost after charging the pivot weight to all but
    # one member of the original cell.
    L=w-d+gamma-2*a
    ans=0
    for u in range(d+1,count+1):
        t=min(light,u)
        top=t+(u-t)*p
        need=max(Wmin,w*(u-d-1))
        if top+b(u)<need:
            return INF
        ans=max(ans,L-(1 if t==u else p))
        if u>1:
            ans=max(ans,ceildiv(L*(need-top),u-1)-top)
            # Sum the cheapest possible costs of the necessary missed
            # visitor pairs, using their individual miss bounds.
            nmiss=max(0,need-top)
            cost=0
            for num,low in ((b(u-t),L-2*p),(t*(u-t),L-1-p),(b(t),L-2)):
                take=min(nmiss,num)
                cost+=take*max(0,low)
                nmiss-=take
            ans=max(ans,ceildiv(cost,u-1))
    return ans

def double_allocation(w,ds,ms,ps,a,gamma,Wmin,t,light,budget):
    # dp[(number of assigned doubles,number from light rows)] = min cost
    best={(0,0):0}
    for d,mc,p in zip(ds,ms,ps):
        if not mc:
            continue
        new={}
        for c in range(0,min(t,mc)+1):
            for f in range(max(0,c-t+light),min(light,c)+1):
                cost=double_row(w,d,p,a,gamma,Wmin,c,f)
                if cost>budget:
                    continue
                for (used,l),prev in best.items():
                    if c+used>t or l+f>light or c+used-l-f>t-light or cost+prev>budget:
                        continue
                    key=c+used,l+f
                    new[key]=min(new.get(key,INF),cost+prev)
        best=new
    return (t,light) in best

@cache
def weight_profiles(ds,l,bound):
    if not ds:
        return [()] if l==0 else []
    if len(ds)==1:
        return [(l,)] if l<=bound else []
    return [(i,)+rest for i in range(min(l,bound)+1)
            for rest in weight_profiles(ds[1:],l-i,bound)
            if ds[0]!=ds[1] or i>=rest[0]]

def light_cost(w,ds,a,H,m,l,ceiling,Wmin,E):
    nz=len(ds)-ds.count(0)
    if not nz or nz==len(ds):
        return True
    for v in weight_profiles(ds,l,min(ceiling,l)):
        cost=sum((w-d)*z for d,z in zip(ds,v))
        if cost>E:
            continue
        inc=[d+1+a+z for d,z in zip(ds,v)]
        if min(inc)<0 or max(inc)>m:
            continue
        # Any light-light double would miss at most two in one light row.
        # Thus each light incidence in a double has a heavy partner.
        left=max(0,sum(inc[nz:])-3*H)
        sizes=[]
        spend=0
        for i in range(nz):
            low=max(0,2*inc[i]-sum(inc[:nz])-H)
            if low>inc[i]:
                break
            spend+=low*v[i]
            left-=low
            sizes.append((v[i],inc[i]-low))
        else:
            for z,slots in sorted(sizes):
                used=min(slots,max(0,left))
                spend+=z*used
                left-=used
            if left<=0 and spend*Wmin<=(E-cost)*max(Wmin,max(inc[nz:])):
                return True
    return False

class Bounds:
    def __init__(self,r):
        self.r=r
        self.N=[0,r-1]

    def cap(self,k,n):
        r=self.r
        other=turan(n,r) + (k-1 if n==k*r+1 else 0)
        return b(n)-(r-1)*other

    def rows(self,k,n,s,limit,report=False):
        if k<3:
            return True
        r=self.r
        x=n-k*r
        a=s-r
        E=2*limit-n*(s-1)
        # get a packing of max independent sets from a sparse rival
        tail=self.floor(k-1,n-s)
        base=max(ceildiv(n*(s-1),2),turan(n,k),b(s)+tail+self.premium(k,n,s,limit,tail))
        q=max(1,ceildiv(n-self.N[k-1],k))
        delta=(b(n)-base)//(r-1)-turan(n,r)
        q=max(q,r+min(0,x)-delta)
        if x==0 and delta<k-1:
            q=r
        if k>=4:
            q=max(q,ceildiv((3*k-2)*n-2*k*(k-1)*r-2*((b(n)-base)//(r-1)),k))
        if q*k>n:
            return False
        gamma=n-self.N[k-2]-2*r
        Wmin=1
        if n>r+self.N[k-1] or r*(s-1)-b(r)+1+self.floor(k-1,n-r)>limit:
            # Any r-set has an independent k-set outside, which must meet
            # all its vertices by edges. The h heaviest contacts suffice.
            Wmin=max(1,max(h*(r//k)+min(h,r%k)-h-b(h) for h in range(1,k+1)))
        for l in range(max(0,k+2*x-k*a),E//q+1):
            maxweight=E-(q-1)*l
            maxcommon=2*(a+maxweight)-gamma
            if x==1:
                gap=self.cap(k,n)-max(base,ceildiv(n*(s-1)+q*l,2))
                maxweight=min(maxweight,k+gap-a)
                maxcommon=min(maxcommon,k+1+2*gap,2*(a+maxweight)-gamma)
            if maxweight<0:
                continue
            Wrow=max(Wmin, r-1-maxcommon)
            P=l+k*a
            Bmax=min(P-2*x-k,k*(r-2))
            if Bmax<0:
                continue
            if Bmax>14:
                return True
            for B in range(Bmax+1):
                m=k+B+x
                if m<0 or (B+1)*l<r*l-E:
                    continue
                doubles=max(0,m-(P-2*x-k-B))
                for ds in partitions(B,k):
                    if ds[0]>r-2:
                        continue
                    left=l
                    raw=0
                    for d in ds:
                        take=min(left,m-1-d-a,maxweight)
                        if take<0:
                            break
                        raw+=(r-1-d)*take
                        left-=take
                    else:
                        if left:
                            continue
                    if m<1+ds[0]+a:
                        continue
                    if raw>E:
                        continue
                    remaining=doubles
                    costs=[]
                    ms=[]
                    ps=[]
                    lightplaces=0
                    for i,d in enumerate(ds):
                        c=ds[int(i==0)]
                        p=min((r-1)//2,1+isqrt(1+d*c),r-2-d)
                        if c==0 and Wrow>2:
                            p=min(p,1)
                        # A row already needs one missing pair if filled to r.
                        count=min(m,1+d+a+min(l,maxweight))
                        if r-1-d-maxcommon>p:
                            if d==0:
                                count=0
                            elif r-1-d>maxcommon:
                                count=min(count,d)
                        if (d+1)*p+b(d+1)<Wmin:
                            count=min(count,d)
                        if count<0:
                            break
                        while count>d+1 and (count*p+b(count)-turan(count,k)<(r-1)*(count-d-1)
                               or (d+2)*p+b(d+2)<r-1):
                            count-=1
                        ms.append(count)
                        if Wrow>2 and d:
                            slots=count
                            for t in range(d+1,count+1):
                                if b(t+1)-turan(t,k)<max(Wrow,(r-1)*(t-d-1)):
                                    slots=t-1
                                    break
                            lightplaces+=slots
                        ps.append(p)
                        remaining-=min(count,d)
                        if count>d:
                            costs.append((max(0,r-1-d-p+gamma-2*a),count-d))
                    need=0
                    if remaining>0:
                        for v,w in zip(sorted(v for v,w in costs),sorted((w for v,w in costs),reverse=True)):
                            need+=v
                            remaining-=w
                            if remaining<=0:
                                break
                    if len(ms)==k and remaining<=0 and max(raw,raw-l+need)<=E:
                        H=P-2*x-k-B
                        if Wrow>2 and ds.count(0)*(a+1)>lightplaces+3*H:
                            continue
                        if Wrow>2 and l<=10 and B<=10 and not light_cost(r-1,ds,a,H,m,l,maxweight,Wrow,E):
                            continue
                        forced=max(0,ds.count(0)*(a+1)-3*H) if Wrow>2 else 0
                        if B<=10 and not double_allocation(r-1,ds,ms,ps,a,gamma,Wrow,doubles,forced,E-raw+l):
                            continue
                        if B<=8 and not any(compatible(r,ds,cs,tuple(ps)) for cs in distributions(ds,tuple(ms),doubles)):
                            continue
                        if B<=10:
                            fills=[]
                            for i,d in enumerate(ds):
                                others=ds[:i]+ds[i+1:]
                                if a+l>=1 and filled_price(r-1,d,others,a,gamma,H,1,Wrow)<=E:
                                    break
                                if x<=0:
                                    fills.append(filled_price(r-1,d,others,a,gamma,H,0,Wrow))
                            else:
                                if x>0 or sum(sorted(fills)[:k+x])>E:
                                    continue
                            if not can_schedule(r,ds,a,gamma,H,Wrow,m,E-raw+l,min(maxweight,4*r)):
                                continue
                        if report:
                            print('possible',k,n,s,limit,'E q lambda',E,q,l,'B ds',B,ds,'cost',raw,need)
                        return True
        return False

    def premium(self,k,n,s,limit,tail):
        r=self.r
        if s<r:
            return 0
        a=s-r
        L=max(0,n-s-self.N[k-2])
        while s+L<=n:
            z=s+L
            degree=z*(s-1)
            low=max((degree+1)//2,degree-(b(z)-(r-1)*turan(z,r)))
            if low+self.floor(k-2,n-z)<=limit:
                break
            L+=1
        M=max(a+1,(r-1)*a)
        # The graph of missing edges on s-1 neighbors has vertex cover
        # number at least a+1. A maximum matching has size h.
        # By Erdos-Gallai we can bound h also by its edge count.
        h=(a+2)//2
        while 2*h+2<=s-1 and max(b(2*h+1),((h-1)*(s-h)+b(h-1)+3 if h<a+1 else h*(s-1-h)+b(h)))<M:
            h+=1
        # For j matching edges, sum the outside degrees of their endpoints.
        j=min(h,(L+3)//4)
        cover=a+1
        # Vertex cover inequality on the missing graph.
        pay=min(cover*L//2-b(cover), (max(cover,L//2+1)+1)*L//4) if 2*cover<=L else (cover+1)*L//4
        paircost=j*L-b(2*j)
        if h>=2:
            # Triangle-free on the 2j endpoints, or a triangle somewhere.
            tri=n-s-self.N[k-3]-3 if k>=3 else INF
            paircost=max(paircost,min(tri,j*L-j*j))
        premium=max(M,paircost,pay)
        # If the residual cannot have a vertex of degree L-1 or less,
        # every missing pair with a minimum-degree endpoint costs L+1.
        if k>=3 and j and L==n-s-self.N[k-2] and L>=r and premium+b(s)+tail<=limit:
            sub=limit-b(s)-premium
            if b(L)+self.floor(k-2,n-s-L)+self.simple_premium(k-1,n-s,L)>sub:
                # Choose j edges maximizing the number t meeting a low endpoint.
                # In a triangle-free missing graph each outsider has at most
                # one neighbor per edge. A low outsider sees only t of them.
                boost=min(t+max(0,ceildiv(M-j*j-(s-1-2*j)*t,j)) for t in range(j+1))
                triamt=n-s-self.N[k-3]-3
                premium=max(premium,min(triamt,j*L-j*j+boost))
        return premium

    def simple_premium(self,k,n,s):
        a=s-self.r
        if a<0:
            return 0
        L=n-s-self.N[k-2]
        return max(1,a*(self.r-1),L-1,2*L-6 if a>=1 and self.r>=5 else 0)

    def options(self,k,n,limit):
        r=self.r
        for s in range(max(1,n-self.N[k-1]),min(n,2*limit//n+1)+1):
            tail=self.floor(k-1,n-s)
            if tail+b(s)>limit:
                continue
            cost=b(s)+self.premium(k,n,s,limit,tail)
            deg=(n*(s-1)+1)//2
            if max(deg,cost+turan(n-s,k-1))>limit:
                continue
            val=max(deg,cost+tail)
            if val<=limit and self.rows(k,n,s,limit):
                lo,hi=val,limit
                while lo<hi:
                    mid=(lo+hi)//2
                    if b(s)+self.premium(k,n,s,mid,tail)+tail<=mid and self.rows(k,n,s,mid):
                        hi=mid
                    else:
                        lo=mid+1
                yield s,lo

    @cache
    def floor(self,k,n):
        if n<=k*(self.r-1):
            return turan(n,k)
        if k==1 or n>self.N[k]:
            return INF
        return min((v for _,v in self.options(k,n,self.cap(k,n))),default=INF)

    def run(self):
        r=self.r
        for k in range(2,r):
            n=k*r+1
            limit=min(k*b(r)+b(r+1),self.cap(k,n))
            opts=list(self.options(k,n,limit))
            if opts:
                yield k,limit,opts
            self.N.append(n-1)
            if k==2 and r>=6:
                self.N[k]-=1
            while self.N[k]>k*(r-1) and self.floor(k,self.N[k])==INF:
                self.N[k]-=1

if __name__=='__main__':
    import sys
    for r in range(3,int(sys.argv[1])+1):
        calc=Bounds(r)
        gaps=list(calc.run())
        print(r, 'remaining', [k for k,*_ in gaps], 'first',gaps[:1], 'N deficits',[k*r-m for k,m in enumerate(calc.N)])
        calc.floor.cache_clear()
