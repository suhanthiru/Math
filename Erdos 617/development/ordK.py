"""Try selected auxiliary claims and show which degree tests remain."""
import sys
from pathlib import Path

base=Path(__file__).resolve().parent.parent / 'verify.py'
body=base.read_text(encoding='utf8').split("if __name__")[0]
body=body.replace('N.append(k*r-int(k==2 and r>=6))','N.append(k*r-(1+int(r>=17))*int(k==2 and r>=6))')
body=body.replace('            N[k]-=1','            N[k]-=1+int(r>=19)')
body=body.replace("                    if not light_test","""                    if gamma>=2*a:
                        if sum(f[i] for i in range(k) if v[i]==0)>m:continue
                    if not light_test""")
body=body.replace('if p*t*u <= basic + d*(c*u+b*t) + b*c*p:',"""if p*t*u <= basic + d*(c*u+b*t) + b*c*p:
                    if p>0:
                        for B1,C1 in ((b,c),(c,b)):
                            A=p*t-min(w,p+t)-d*B1
                            B0=p*u-min(w,p+u)-d*C1
                            C=t*u-min(w,t+u)-B1*C1
                            if min(A,B0,C)<=0:break
                            if A*B0<=p*p*(t*u-C) or A*C<=t*t*(p*u-B0) or B0*C<=u*u*(p*t-A):break
                        else:continue""")
body=body.replace('        for D in range(k*(a-1)',"""        if k>=3 and k<r and x>=0:
            spare = B(n)-w*(T(n,r)+(k-1)*x)-ceil(n*(s-1)+packing*lam,2)
            if spare<0:continue
            deficiency=0
            while deficiency<k*w:
                total=deficiency+1
                if min((T(total,b)+total+(k-1)*(1-x)*b
                        for b in range(1,min(w,total)+1)),default=INF)>spare:break
                deficiency=total
            cutoff=min(cutoff,k-1-a+x+deficiency)
        for D in range(k*(a-1)""")
body=body.replace('                for v in weights(lam, d, cutoff):',"""                if not H and x>=0:
                    b=d[-2]+1
                    if (b+1)*(b+isqrt(w+(b-1)**2)+2)<w:continue
                for v in weights(lam, d, cutoff):""")
body=body.replace("        }.get(r,())","        }.get(r,aux)")
body=body.replace("    other_misses = sum(ranks[:unmarked])", """    other_misses = min(sum(ranks[:unmarked]),group_max(w,d,rest,W,unmarked,exact))
    if other_misses<0:return False""")
body=body.replace("        forced = T(unmarked,len(rest)+1-ell)","""        forced = T(unmarked,len(rest)+1-ell)
        if len(rest)-ell==1 and unmarked:
            upper=lights+z*unmarked+group_edges(w,d,rest[-1],unmarked)
            if upper<max(W,w*(count-d-1)):return False""")
body=body.replace("available-2*H-cL", "available-2*H-cL+(cL+max(0,2*cL-H) if W>=6 else 0)")
body=body.replace("    count = d.count(0)\n    available", """    count = d.count(0)
    if H==1 and W>=3 and m in f[count:]:
        center=f.index(m,count)
    else:center=-1
    available""")
body=body.replace("        Z = max(0,available-", """      for extra in range(2 if center>=0 and cL==0 else 1):
        Z = max(0,available+extra-""")
body=body.replace("                if d[i] and z<Z-m+f[i]:", """                if center>=0 and cL==0 and i==center and h+extra!=1:continue
                if d[i] and z<Z-m+f[i]:""")
body=body.replace("        rows.append(detailed_choices", """        if zmax:
            zmax=min(zmax,m-max([f[j] for j in range(k) if d[j]>0 and i!=j]+[0]))
        rows.append(detailed_choices""")
body=body.replace("    # In the W>=3 branch, fix", """    if not transfer and W>=3 and 0<k-count<=2:
        total=0
        sched={(0,0,0):0}
        for i,rr in enumerate(rows):
            nxt={}
            for c,h,z,ordinary in rr:
                if ordinary>budget: continue
                cost=0
                if z:
                    cost=z*min(single_swap(w,a,gamma,W,d[i],v[i],d[j],v[j],f[j]) for j in range(count))
                t=max(0,c-z-h)
                if d[i] and t:
                    if k-count<2: continue
                    j=k-1 if i==k-2 else k-2
                    cost+=t*single_swap(w,a,gamma,W,d[i],v[i],d[j],v[j],t)
                if 2*h>0 and k>=3:
                    tr_min=int(h==1)
                    cost+=100*tr_min*triple_bounds(w,d[i],d[:i]+d[i+1:],W,a,cutoff)[1]
                for (c0,h0,z0),y in sched.items():
                    index=c0+c,h0+h,z0+z
                    if c0+c<=m and h0+h<=H and z0+z<=available and cost+y<=100*budget:
                        nxt[index]=min(nxt.get(index,INF),cost+y)
            sched=nxt
        if not any((m,H,t) in sched for t in range(max(0,available-(2 if W>=6 else 3)*H),available+1)):return False
    # In the W>=3 branch, fix""")
body=body.replace("            certified[k,k*r]=value","""            certified[k,k*r]=value
            if value>cap(k,k*r):
                N[k]-=1
                if k==4:
                    exclude(k,k*r-1,cap(k,k*r-1))
                    N[k]-=1""")
body=body.replace("            result=feasible(r,k,n,s,limit,q,gamma,W)",
                  """            print('Testing',r,k,n,s,limit,q,gamma,W, flush=True)
            if preview or (start and k<start):continue
            result=feasible(r,k,n,s,limit,q,gamma,W)""")
body=body.replace("                        return d,v,H,passed,budget", """                        if not matrix_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget):
                            continue
                        return d,v,H,passed,budget""")
body=body.replace('                    if gamma>=2*a:',"""                    if k==4 and W>=6:
                        g=w+d[-1]*d[-2]
                        cap=2*W*W
                        if g<W*W//3:cap=max(cap,ceil(2*(W**4-3*g*g),W*W-g))
                        quad=(cap-w-a+sum(min(w-d[i]-W-W*f[i],1-ceil(W*W*f[i],w-d[i]-1)) for i in range(k) if w-d[i]>W))
                        if d.count(0)>=2 and W>=6 and H>=2:
                            loss=1+isqrt(1+d[-1]*d[-2])
                            if d.count(0)==3:loss=1
                            if loss<W:
                                bills={0:cap-w-a}
                                for i in range(k):
                                    l=w-d[i]-1
                                    pay={}
                                    for c0,prev in bills.items():
                                        for c in range(f[i] if d[i] else 1):
                                            credit=min(l+1-W-W*(f[i]-c)-c*loss,1-ceil(W*W*(l*(f[i]-c)+c*loss),l*l)) if l else -INF
                                            pay[c0+c]=min(pay.get(c0+c,INF),prev+credit)
                                    bills=pay
                                quad=max(quad,min((v0 for c0,v0 in bills.items() if c0>=m-H+1),default=INF))
                        if min(w-z for z in d)<=W or quad>budget:
                            if d.count(0)==3:
                                if m>f[-1]:continue
                                maxcost=max((t*9+u*4+(m-t-u)+B(m) for t in range(H//2+1) for u in [H-2*t] if t+u<=m),default=0)
                                if maxcost<max(W,w*(m-d[-1]-1)):continue
                            if not shape_four(w,d,f,W,H,m):continue
                            Hmx=1
                            if m>sum(f[j] for j in range(k) if d[j]):continue
                    if gamma>=2*a:""")
exec(body)
@cache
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

@cache
def group_max(w,d,rest,W,n,exact):
    if not n:return 0
    if not rest:return -100000
    b=rest[-1]
    if W>=3 and not b:
        return -100000 if exact else n
    cap=group_limit(w,d,b,n)
    return max(cap[j]+group_max(w,d,rest[:-1],W,n-j,exact) for j in range(n+1))

@cache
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

@cache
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

def matrix_test(w,k,d,v,f,a,gamma,H,W,cutoff,m,x,budget):
    if W<3 or H>5:return True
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
        slots=[f[i]-trace[i][0] for i in range(k)]
        expenses=0
        slack=sum(z for c,h,z,cost in trace)+2*H+sum(c for c,h,z,cost in trace[:ell])-light
        if slack<0:return False
        for i,(c,h,z,cost) in enumerate(trace):
            need_marks=0
            if d[i] and c>d[i] and k-ell==2:
                b=d[-1] if i==k-2 else d[-2]
                rest=d[:i]+d[i+1:]
                lights=z+conflict_limit(w,(0,)*ell,z) if z else 0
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
        return expenses<=100*budget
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

def shape_four(w,d,f,W,H,m):
    agg={(0,0)}
    for i,di in enumerate(d):
        if not di:continue
        nx=set()
        rest=d[:i]+d[i+1:]
        hmax=triple_bounds(w,di,rest,W,0,INF)[0]
        for c in range(f[i]+1):
            for h in range(H+1):
                for t in range(h//2+1):
                    s=h-2*t
                    g=c-t-s
                    if g<0:continue
                    A=group_max(w,di,rest,W,g,False)
                    if c>di and t*(W-1)+s*hmax+A+B(c)<max(W,w*(c-di-1)):continue
                    nx.update((u+c,v+h) for u,v in agg if u+c<=m and v+h<=H)
                    break
        agg=nx
    return (m,H) in agg

if __name__=='__main__':
    r=int(sys.argv[1])
    start=int(sys.argv[2])
    preview=start<0
    aux=tuple(map(int,sys.argv[3:]))
    print(verify(r),flush=True)

