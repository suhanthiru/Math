"""Integer checks for ranked.md. Run with python -B ranked.py."""
from math import isqrt

Q=10**9
R=Q//500
U=360*Q//1000
M=Q//1000
stats=[0]*3

def up(a,b):
    return -((-a)//b)

def root(n):
    return 1+isqrt(n-1) if n else 0

def data(d,b,V,Vi):
    # d and b upper bounds, V and Vi correspond to b and d, respectively
    rho=min(R,d,b)
    D=up(b*d+rho*(Q-b-d),Q)
    m=min(V, up(rho*max(V,Vi),Vi)+root(up(b*d*V,Vi)))
    return D,m,Q-d-rho

def normalized(l,h):
    # upper bound for D/d at d>=l with other deficit <=h
    if l<=R:return Q-l
    return h+up(R*(Q-h-l),l)

def combined(z,v,b):
    # source deficit >=z, largest deficit <=b, v indexed by target type
    return up(v[1]*(Q-z)+max(0,v[0]-v[1])*b,Q)

def out_cost(b,V,dlo,d,Vi,X,nu,n):
    high=0
    if V<=nu:return 0
    def cover(l,h,t,u,depth):
        nonlocal high
        stats[0]+=1
        D,m,c=data(h,b,V,Vi)
        g=up(D*u,Q)
        m=min(m,root(up(g*V*Q,Vi)))
        if m<=nu:return
        assert c>m
        # For each mass y<=X, P<=nu*y + value*d.
        C=up(m*(Q-t)*normalized(l,b),(c-m)*Q)
        A=4*(Q*g-m*l-nu*(c-m))+m*X
        if A<=0:
            val=C
        elif l:
            val=C+up(A*X,4*(c-m)*l)
        else:
            val=10*Q
        if val<=high:return
        if depth==0 and val<10*Q:
            high=val
            return
        if (h-l)*Q>=(u-t)*d or val>=10*Q:
            s=(l+h)//2
            assert l<s
            cover(s,h,t,u,max(0,depth-1))
            cover(l,s,t,u,max(0,depth-1))
        else:
            s=(t+u)//2
            cover(l,h,t,s,depth-1)
            cover(l,h,s,u,depth-1)
    cover(dlo,d,0,Q,n)
    return high

def range_x(j,I,V,nu,n):
    l,b=I[j]
    X=Q
    ans=None
    for _ in range(5):
        rates=[]
        for i in range(2):
            rates.append(0 if i==j==0 else out_cost(b,V[j],*I[i],V[i],X,nu,n))
        C=combined(l,rates,I[0][1])
        vals=[]
        for slope,p in [(nu,C),(V[j],0)]:
            y=Q-R-slope
            if y*y>=2*Q*(b+p):
                u=y-isqrt(y*y-2*Q*(b+p))
                vals.append((u,slope,p))
        if not vals:break
        u,slope,p=min(vals)
        # X valid by earlier steps, extra R/2 handles first crossing
        if u>=X:break
        ans=(u,slope,p)
        X=u
    return ans

def incoming(l,h,Z,bl,b,V,Vi,X,n):
    high=0
    def cover(a,B,t,u,depth):
        nonlocal high
        stats[1]+=1
        D,m,c=data(h,B,V,Vi)
        g=up(D*u,Q)
        rem=up(D*(Q-t),Q)
        dn=up(normalized(a,h)*(Q-t),Q)
        m=min(m,root(up(g*V*Q,Vi)))
        assert m<c
        A=Q-R-V
        if A*A>=2*Q*B:
            xb=up(2*Q*Q,A+isqrt(A*A-2*Q*B))
        else:
            assert a
            xb=up(X*Q,a)
        if a:
            xb=min(xb,up(X*Q,a))
        x=min(X,up(xb*B,Q))
        # maximum P divided by the source deficit
        C=up(m*dn,c-m)
        L=max(0,4*(Q*g-m*l)+m*x)
        P=min(up(m*xb,Q),C+up(xb*L,4*Q*(c-m)))
        H=Z-V-m
        M=up(x,2)
        if H>0 and H*H-8*Q*rem>4*R*R:
            M=min(M,up(2*Q*rem,H+isqrt(H*H-8*Q*rem)))
        # D/b using X/b, M<=x/2 rounded up
        T=max(up(M*max(0,2*x-M),2),M*(2*M+R))
        Y=min(x*x,2*T)
        value=min(up(x*xb,2*Q),up((2*M+R)*xb,2*Q))
        if a:value=min(value,up(Y,2*a))
        cost=P+value
        if cost<=high:return
        if depth==0:
            high=cost
        elif (B-a)*Q>=(u-t)*b:
            s=(a+B)//2
            cover(s,B,t,u,depth-1)
            cover(a,s,t,u,depth-1)
        else:
            s=(t+u)//2
            cover(a,B,t,s,depth-1)
            cover(a,B,s,u,depth-1)
    cover(bl,b,0,Q,n)
    return high

def test(i,l,h,I,V,S,info,Beta,n):
    Z=Q+l-S[i]-2*R
    X,nu,C=info[i]
    A=Q-R-V[i]
    if A*A>=2*Q*h:X=min(X,A-isqrt(A*A-2*Q*h))
    def T(x):
        beta=max(2*Beta[i],Z-2*x)
        return beta*(2*(Z-2*x)-beta)
    def good(x):
        return T(x)>8*h*Q-4*x*(2*Q-x-R)+8*min(C*Q+nu*x,V[i]*x)
    if T(X)<=0 or not good(X):return False,'endpoint',i,l,h,info,Beta,X,T(X)
    if good(0) and T(X)>8*h*Q-4*X*(2*Q-X-R-2*V[i]):return True,
    # Use one affine bound to the right of a split
    left,right=0,X
    while right-left>1:
        t=(left+right)//2
        if good(t):right=t
        else:left=t
    def right_ok(fee,v):
        return all(T(y)>8*(h+fee)*Q-4*y*(2*Q-y-R-2*v) for y in (right,X))
    if not (right_ok(C,nu) or right_ok(0,V[i])):return False,'slope',i,l,h,info,Beta
    costs=[0 if i==j==0 else incoming(l,h,Z,*I[j],V[j],V[i],info[j][0],n) for j in range(2)]
    A=combined(l,costs,I[0][1])
    gap=T(right)//(8*Q)-A
    if gap<=0:return False,'demand',i,l,h,right,gap,A,costs,info,Beta
    return True,gap

def scenario(l,h,a,k,nu0,nu1,n,sub=8):
    small=l==0
    I=[(l,h),(0,h if small else U-l)]
    if small:
        I[0]=(0,h)
        nu0=nu1
        a=1000
        k=0
    V=[R+up(h*1000,a),R+up(I[1][1]*a,1000)]
    assert U<Q and a>=1000 and 0<min(V)<=max(V)<Q-R
    st=root(I[1][1]**2+R*Q)+k*M
    S=[up(h*I[1][1]+R*Q,st),st]
    info=[range_x(j,I,V,u*M,n) for j,u in enumerate((nu0,nu1))]
    if None in info:return False,'X',info
    Beta=[]
    for i in range(2):
        cap=0
        for j in range(2):
            if i==j==0:continue
            x=info[j][0]
            t=x+V[j]-S[i]
            cap=max(cap,up(t+root(t*t+4*S[i]*x),2))
        Beta.append(cap)
    margin=Q
    for i in range(int(small),2):
        def recurse(lo,hi,depth):
            nonlocal margin
            stats[2]+=1
            result=test(i,lo,hi,I,V,S,info,Beta,n)
            if not result[0]:
                if depth:
                    mid=(lo+hi)//2
                    fr=recurse(mid,hi,depth-1)
                    if not fr[0]:return fr
                    return recurse(lo,mid,depth-1)
                return result
            if len(result)>1:margin=min(margin,result[1])
            return True,
        res=recurse(*I[i],sub if i else 0)
        if not res[0]:return res
    return True,margin

settings=(
    (180,1000,0,10,10),(190,1000,30,15,10),(200,1000,50,15,10),
    (210,1200,80,15,10),(220,1400,110,20,10),(230,1200,130,20,5),
    (240,1400,160,25,5),(250,1200,160,25,5),(260,1600,200,30,5),
    (270,1400,200,30,5),(280,1800,240,30,5),(290,2000,250,30,5),
    (300,2200,280,30,5),(310,2400,280,30,5),(320,2800,320,25,5),
    (330,3000,320,25,5),(340,3000,320,25,5),(350,4500,350,15,5),
    (355,5500,350,15,5),(360,8000,350,10,5))

def pick(d):
    D,A,K,N,L=next(t for t in settings if d<=t[0])
    if d<=180:return (A,K,N,L)
    if d==320:return 2600,315,27,6
    if d>=345:
        a=4000 if d<=356 else 5000 if d<=358 else 6000
        return a,345,(70000+a//2)//a,6
    d0,a0,k0,n0,l0=max(t for t in settings if d>t[0])
    return tuple((x*(D-d)+y*(d-d0)+5)//10 for x,y in zip((a0,k0,n0,l0),(A,K,N,L)))

def run():
    passed=[0,0]
    gap=Q
    for d in range(180,361,2):
        a,k,n0,n1=pick(d)
        lo=0 if d==180 else (d-2)*M
        for n in (11,14):
            res=scenario(lo,d*M,a,k,n0,n1,n,8)
            if res[0]:break
        if not res[0]:raise ValueError(d,res)
        passed[n==14]+=1
        gap=min(gap,res[1])
    print("Passed",sum(passed),"cases at depths 11, 14:",passed)
    print("Boxes visited (outgoing, incoming, target):",stats)
    print("Lower bound for slack on tested incoming costs:",gap,"/",Q)
if __name__=='__main__':
    run()
