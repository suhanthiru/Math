"""Integer arithmetic checks for pressure.md and its use of joint.md.
All rates are in units 1/S. Run with assertions enabled.
"""
from math import isqrt
from functools import cache

S=600_000_000_000
U=S//1000
R=S//500
G=S-R
A=99*U
W=285*U
BETA=334*U
B0=300*U
TAIL=640*U
stats=[0]*7
gap=S
SIG=160*U
BIG=False

def threshold_degree():
    return 2*SIG if BIG else B0

def up(a,b):
    assert b>0
    return -(-a//b)

def mul(x,y):
    return up(x*y,S)

def div(x,y):
    return up(S*x,y)

def root(x):
    return isqrt(x-1)+1 if x else 0

def pos(a):
    return max(0,a)

def stretch(a,v):
    x=G-v
    p=div(x-isqrt(x*x-2*S*a),a)+1
    assert S<p<2*S and p*(2*S*x-a*p)>=2*S**3
    return p

def controls(h):
    return prepare(h,SIG)

def cut(h):
    return (101,101,101,102,115,136,150,150,139,125)[h-2]*U

@cache
def prepare(h,SIG):
    V=cut(h)
    P=stretch(A,V)
    L=297*U
    # Controls for assigned light visitors.
    assert SIG<=B0 and V>=A+R and BETA*V>R*S and 0<BETA<=S//2 and 0<2*SIG<S and B0<=2*SIG
    assert V<L and L*BETA<W*S
    assert BETA*L*(2*S*(G+A*S//W)-(2*S+BETA)*L)>=2*A*S**3
    assert 2*BETA*G>=(2*S+BETA)*W
    P2=stretch(A,L)
    assert 0<=(P2-P)*A<=BETA*(L-V)
    x=mul(P,A)
    assert x+V<=B0 and 2*S-2*L-x-R>=4*SIG
    lam=div(S,P)
    for k in range(4096):
        lo=V+(L-V)*k//4096
        hi=V+up((L-V)*(k+1),4096)
        d=A-A*BETA*lo//(W*S)
        p=stretch(d,hi)
        r=pos(p-(BETA*lo-R*S)//d)
        y=mul(r,d)
        assert y+hi<=B0 and r<P
        assert r*(2*hi+y)<=2*119*U*S
        lam=max(lam,div(S-r*(2*S-2*hi-y-R)//(2*S),P-r))
    assert lam<S and 2*SIG*P<S*S
    chi0=div(S,2*SIG)-S
    chi=chi0+S-S*S//lam
    eta=P-S
    y=div(chi0-eta,chi)
    assert chi>0 and chi0>=S and S>=y>1 and mul(eta,TAIL)<=200*U
    assert S-A-root(R*S+A*A)>2*(R+mul(chi0,A)+SIG)
    J0=S-max(x,up(W,2))-up(R,2)
    V0=V-div(R,BETA)
    assert 0<V0<V<J0
    return V,P,eta,lam,chi,y,J0,V0

@cache
def pressure(h,lower,count=192):
    # (21) prices light-light pairs. (22) covers heavy-light assignments.
    V=cut(h)
    P=stretch(A,V)
    x=mul(P,A)
    q=319*U
    b=root(R*S+A*A)
    assert 2*S-2*297*U-x-R>=4*q
    assert S-A-b-2*q>=2*(R+mul(A,div(S,2*q)-S))
    kap=div(x,2*q)+div(A+R,2*q+b)
    assert 0<kap<S
    eps=119*U
    for i in range(count):
        lo=A*i//count
        hi=up(A*(i+1),count)
        for X in (S,stretch(hi,V)):
            Y=min(X,div(W*(A-lo),A*lo)) if lo else X
            y=mul(Y,hi)
            rho=min(S,div(R,lo)) if lo else S
            if X>S:rho=min(rho,X-S)
            b=S-lower
            t=b+mul(rho,h*(S-lo)-b)
            c=mul(max(V,y),t)+up(V*y*Y,4*S*S)
            cost=min(mul(V,Y),div(c,G-V))+up(Y*(2*X-Y)*hi,2*S*S)
            eps=max(eps,cost)
    return kap,eps

def repair(h,u,v,D,L,cap,H,prec=48):
    V,P,eta,lam,chi,y,J0,V0=controls(h)
    p=min(div(cap,V),up(S*(cap*V+S*H),J0*V),up(S*(cap*V0+(J0-V0)*L),J0*V0))
    q=min(mul(A,p),mul(BETA,D))
    aa,bb=A*cap,W*D
    q0=min(q,up(aa*bb,(aa+bb)*(S-A))) if aa+bb else 0
    bins=[]
    for i in range(prec if q else 1):
        lo,hi=q*i//prec, up(q*(i+1),prec)
        save=quad=0
        if lo:
            # Minimize in j before bounding the denominator.
            j=min(q0,lo,pos(2*W*D//(S-A)-lo))
            den=D-(S-A)*j//W
            if den:
                save=V*(S-A)*pos(lo-q0)**2//(A*den*S)
            quad=R*lo**2//(A*(D-V*lo//W))+lo**3//(p*D)
        bins.append((hi,save,quad))

    def K(t,s=S):
        assert s*h>=S and s<=S and t>=S
        ell=h*s+mul(t,p)
        assert 2*R*ell<=S*S
        # Replace the exact multiplier t by bounds [t-1,t].
        tl=t-1
        term=max(pos(t*hi-s*u)**2-2*s*tl*S*save-tl*tl*S*quad
                 for hi,save,quad in bins)
        return up(R*(ell*ell-h*s*s),2*s*S)+up(R*(S-s)*pos(v),S*S)+up(term,2*s*S*S)

    k0=up(R*S*h*(h-1)-2*(S-h*R)*pos(u)+max(u*u,v*v),2*S)
    t=div(S,BETA)
    km=K(t)
    k1=K(S)-pos(2*S*S-2*R*(h*S+p)-S*pos(v))*pos(u-q)//(2*S*S)
    X=min(k1,up((S-BETA)*k0+BETA*km,S))
    if X<0:return None
    k2=K(2*S)
    qmin=S+u-div(k2,G)
    theta=S
    if qmin>0:
        r=up(X*S*S,qmin*qmin)
        if r<=165*U:
            theta=105*U+up(825*r,1000)+up(11*r*r,S)
    M=min(k2,mul(theta,X)+up(BETA*km,S-BETA))
    for s in [250*U,350*U,450*U,550*U,650*U,750*U,850*U,950*U,
              up(S,h),t*theta//(S+theta)]:
        if s*h<S or s>S:continue
        coeff=pos(t*theta-s*(S+theta))
        M=min(M,up(BETA*(K(t,s)+up(X*coeff,S*S)),S-BETA))
    B=M-min(G*u//S,u)
    return (M,B) if B>=0 else None

def penalty(j,c,b,d):
    # S^2 times an upper bound for max_{0<=x<=d} (c+bx)_+^2-x^2/j.
    r=S*S-j*b*b
    assert b>=0
    if r>0 and j*b*c*S<=r*d:
        return up(pos(c)**2*S*S,r)
    return max(pos(c)**2,pos(c+mul(b,d))**2-d*d//j)

def setup(h,j,u,D,H,cap,M):
    V,P,eta,lam,chi,y,J0,V0=controls(h)
    a=min(A,D)
    hcap=min(H,mul(a,y))
    Jb=S-up(W+R,2)-j*(R+SIG)
    c=S+(1+j)*eta-S*W//(2*A)
    e=pos(j*chi-S*S//lam)
    cc=pos(c+mul(e,y))
    Jr=Jb-pos(mul(c,a))
    J=max(Jr-mul(e,hcap), Jb-mul(cc,a))
    assert e>=0 and Jb>=max(W,mul(cc,A)) and Jb>=Jr>=J>0
    JL=J
    hi=Jb
    for _ in range(18):
        t=(hi+JL)//2
        # Suffices to test the endpoints and the intersection of two lines.
        k=up(t*W*A,y*A+t*W)
        z=mul(cc,min(a,k))
        if max(z,mul(c,a)+up(e*t*W*(A-a),A*S*S))<=Jb-t:
            JL=t
        else:
            hi=t
    rate=min(div(cap,J),div(W,Jb))
    Pj=min(div(cap,J),div(cap+mul(e,mul(rate,H)),Jr),div(cap+mul(cc,mul(rate,D)),Jb))
    lines=[(mul(A,Pj),0),(mul(rate,D),rate)]
    for d in [0,min(D,A),min(D,A*j)]:
        z=W*(D-d)
        v=z*S//(A*cap+z) if A*cap+z else 0
        intercept=up(v*v*A*cap+(S-v)**2*W*D,S*S*J)
        slope=(S-v)**2*W//(S*J)
        if slope<=S:
            lines.append((intercept,slope))
    mg=div(M,G)
    def threshold(t,q,hp,extra,affected,second):
        n=h-int(affected==2)
        assert S>=t>0 and n*S>=hp>=n*q and 1<=affected<=j
        if affected==1:second=0
        assert 0<=second<=S
        ell=mul(t,hp+Pj+extra)+S+second
        count=ell*ell-(t*hp)**2//(n*S*S)-S*S-second*second
        assert 2*R*ell<=S*S
        inc=mul(A,extra)+mul(S-q,mg)-u
        limit=min(A+mul(second,A),D)
        residual=min(penalty(affected,mul(t,b+inc),S-t*l//S,limit) for b,l in lines)
        Q=pos(lines[0][0]+inc)
        tail=up(R*pos(S-t*q*n//S)*Q,S*S)
        # Omitting an exempt row and bounding its cost by zero is worst.
        if affected==2:assert Q+limit+mg+R<G
        return M+mul(R,mg)+tail+up(R*count+S*residual,2*t*S)

    return hcap,Jb,JL,rate,threshold,Pj,min(b for b,t in lines)

def scorer(h,j,u,D,H,cap,M):
    hc,Jb,JL,rate,threshold,Pj,weighted=setup(h,j,u,D,H,cap,M)
    F=S-j*R
    def score(n,d1,d2,light,loss,extra=0,tmax=S,hl0=0,second=S,own=0):
        # Sampling parameters are choices. One successful pair q,t suffices.
        global gap
        count=h-int(n==2)
        if d1<=0 or light<=0 or d2<=0 and count>1:return False
        for z in (1000,680,500,820,420,600,920,750,550,875,350):
            q=z*U
            hp=min(count*S,count*q+div(loss-pos(q*F//S-own) if own else loss,F))
            e=q*F//S
            hl=min(max(d1*light,hl0),e*light)//S
            hh=min(d2,d1*e//S,e*e//S)
            if count==1:hh=S
            if min(hl,hh)<=0:continue
            # Suggested balance of the three products.
            t=tmax
            if count>1:
                t=min(t,div(hl,hh))
                if n==2:t=min(t,root(up(light*light*S,hh)))
            elif n==2:
                t=min(t,div(light,d1))
            if t<=0:continue
            need=threshold(t,q,hp,extra,n,second)
            price=min(hl,t*hh//S if count>1 else S,light*light//t if n==2 else S)
            if price>need:
                gap=min(gap,price-need)
                return True
        return False
    def clique(d1,d2,light,v):
        # Single affected light clique only. Sample all rows with q=t=1.
        global gap
        if d1<=0 or d2<=0 or light<=0:return False
        count=(h*S+Pj)**2-h*S*S
        hh=M+mul(R,div(M,G))+up(R*count+S*pos(weighted-u)**2,2*S*S)
        B=M-min(G*u//S,u)
        hl=div(B+mul(R,Pj)+mul(A,weighted),light)+v+h*R
        g=S-div(hh,d2)-div(hl,d1)
        if g>0:gap=min(gap,g)
        return g>0
    return hc,Jb,JL,rate,score,clique

def pair_test(h,u,D,H,cap,M,B,tau,g,splits=48):
    V,P,eta,lam,chi,y,J0,V0=controls(h)
    a=min(A,D)
    hc,Jb,JL,rate,score,clique=scorer(h,2,u,D,H,cap,M)
    F=S-2*R
    B0=threshold_degree()
    mg=div(M,G)
    def base(t):
        return F-2*mul(g,t)+B*t*t//(S*S)-max(B0,2*mul(tau,t))
    assert tau>0 and 2*tau<=G
    # The cap T of Section 5. The two separate list bounds
    # account for their shared cost H.
    def debit(s):
        if 2*tau*(G+S)>G*S:return mg
        return min(mg,div(H+R+B-B*s*s//(S*S),G))
    d1=base(S)-debit(S)
    pairs=[]
    for k in range(splits):
        t=707*U+293*U*k//splits
        s=707*U+up(293*U*(k+1),splits)
        # s bounds the larger weight. The upper bound on the smaller
        # weight may be even larger at the first tiny interval.
        b,c=base(s),base(root(S*S-t*t))
        d,r=debit(t),debit(isqrt(S*S-s*s))
        assert d+r>=mg
        pairs.append((b,c,d,r))
    def test(lo,hi,depth):
        stats[3]+=1
        loss=min(cap,div(H-lo,JL))
        light=S-a-2*(R+SIG+mul(eta,a)+mul(chi,hi))
        if d1<=loss or light<=0:
            ok=False
        else:
            d2=min(min(pos(b-f-loss)*pos(c-mg+f),pos(c-r-loss)*pos(b-mg+r))//S
                   for b,c,f,r in pairs)
            low_light=min(hi,H-lo,up(H,2))
            high=S-a-2*(R+SIG+mul(eta,a)+mul(chi,low_light))
            second=div(light,high)
            ok=True
            for n in (2,1):
                m=h-int(n==2)
                budget0=mul(2*(tau+g),root(m*S*S))+2*B0+mg+loss-B
                if not score(n,d1-loss,d2,light,budget0,second=second):
                    ok=False
                    break
        if ok:return True
        if not depth or lo==hi:return False
        mid=(lo+hi)//2
        return test(lo,mid,depth-1) and test(mid,hi,depth-1)
    return test(0,hc,8)

def single_test(h,u,v,D,H,cap,M,B,tau,g,detail=False):
    # The flag values 1 and 2 denote a high affected and a high ordinary index.
    chi0=div(S,2*SIG)-S
    V,P,eta,lam,chi,y,J0,V0=controls(h)
    a=min(A,D)
    hc,Jb,JL,rate,score,clique=scorer(h,1,u,D,H,cap,M)
    F=S-R
    sr=root((h-1)*S*S)
    def high_cost(k,coef,z,v):
        # Maximum extra loss from one exceptional ordinary row.
        t=k*W*(A*coef+S*z)-v*A*S*S
        if A*coef<=S*z:return 0
        return max(0,up(pos(t)**2,4*k*W*A*coef*S**3)-k*W*z//(S*S))
    def test(l,b,c,d,mode,depth):
        stats[4]+=1
        charges=int(mode>=2)+mode%2
        drop=b-charges*SIG if mode>=2 else 0
        f=b-int(mode>=2)*SIG if mode%2 else SIG
        hh=b-charges*SIG
        light=max(V,F-mul(P,a)-mul(chi,d)-f)
        m=min(cap,div(H-c,JL)+mul(rate,drop))
        outside=max(l,F-g-max(tau,hh))
        loss=mul(tau+g,sr)+hh+m+pos(F-l)
        hl0=0
        if mode==3:
            U1=F-mul(P,a)-mul(chi,d)
            def product(p):
                cut=div(H-c,JL)+mul(rate,b-p-SIG)
                return (l-cut)*max(V,U1-p)
            hl0=min(product(SIG),product(f),product(max(SIG,min(f,U1-V))))
        if l>=S//2 and clique(l-m,(l-m)*outside//S,light,v):return True
        if score(1,l-m,(l-m)*outside//S,light,loss,hl0=hl0,own=l):
            return True
        if m>0 and l<=490*U and outside>m and cap:
            trigger=b if mode%2 else threshold_degree()
            U0=S-2*R-trigger-SIG
            for k in [S*S//Jb,2400*U,3000*U,4200*U,3650*U,4600*U,5000*U,6500*U,1800*U,3500*U,3250*U]:
                # Protect mass on the prescribed point's own list.
                f0=pos(S-k*(U0-mul(S+2*eta,a))//S)
                if f0>=S:continue
                m0=U0-div(S-f0,k)
                if m0<0:continue
                r=isqrt(m0*S**3//(A*(S+2*chi0)))
                val=up(k*W*(S+2*chi0)*pos(S-r)**2,(y-1)*S**3)
                more=0
                if drop:
                    more=max(high_cost(k,S+2*eta,m0-drop,0),
                             high_cost(k,S+2*chi0,m0-drop,val*(y-1)//S))
                own=l-min(m,mul(f0,min(b,cap))+mul(val,H-c)+more)
                if own<=l-m or own<=0:continue
                extra=mul(pos(k-S*S//Jb),min(b,cap))
                tmax=min(S,S**3//(k*min(W,cap)))
                a1=min(own,outside-m)
                a2=min(l*(outside-m),own*(outside-m+l-own))//S
                if score(1,a1,a2,light,loss,extra,tmax,hl0,own=l):
                    stats[5]+=1
                    return True
        if not depth or l==b and c==d:
            if detail:print("single",l,b,c,d,mode,light,m,outside,loss)
            return False
        if b-l>=(d-c)*2:
            mid=(l+b)//2
            return test(l,mid,c,d,mode,depth-1) and test(mid,b,c,d,mode,depth-1)
        mid=(c+d)//2
        return test(l,b,c,mid,mode,depth-1) and test(l,b,mid,d,mode,depth-1)
    for mode in [2,1,0,3]:
        lb=max(threshold_degree(),2*SIG if mode==3 else SIG)
        if not test(lb,S+div(M,G),0,hc,mode,15):return False
    return True

def check(h,low,hi,u,v,prec=32,detail=False):
    global SIG,BIG
    stats[0]+=1
    V,P,eta,lam,chi,y,J0,V0=controls(h)
    paid=pos((h-2)*W-up(W*(TAIL-low),A))
    if paid>S:return True
    low=max(low,u-R,(-v*S)//eta)
    D=min(hi,S-paid+v)
    if low>D:return True
    cap=S-paid+v-low
    L=mul(eta,D)+v
    H=mul(lam,L)
    if min(cap,L)<0:return True
    kap,eps=pressure(h,low//(10*U)*(10*U))
    H=min(H,div(mul(eps,D)+max(v,mul(G,v)),S-kap))
    if H<0:return True
    res=repair(h,u,v,D,L,cap,H,prec)
    if res is None:return True
    stats[1]+=1
    M,B=res
    # A wide box can pass to subdivision without further computation.
    if B>150*U or M>180*U:return False
    tau=max(B0//2,root(up(B*S,2)))
    g=div(B,2*tau)
    if detail:print("box",h,low,hi,u,v,D,H,cap,M,B,tau,g)
    # The choice of parameters precedes all payments.
    order=(205,185,160,210,195) if v>=25*U else (160,180,195,205,210)
    for qsig in order:
        SIG=qsig*U
        for BIG in ((False,True) if h>=9 else (False,)):
            if not pair_test(h,u,D,H,cap,M,B,tau,g,48 if prec<=64 else 200):
                if detail:print("pair fails",SIG,BIG)
                continue
            stats[2]+=1
            if single_test(h,u,v,D,H,cap,M,B,tau,g,detail):
                return True
    return False

def prove(h,low,hi,u,v,depth=0):
    eta=controls(h)[2]
    u=max(u,-mul(eta,hi))
    v=min(v,hi+R)
    if u>v:return
    if (v-u<25*U or depth>=7) and check(h,low,hi,u,v,32 if depth<8 else 96):return
    if depth>=18 or max(hi-low,6*(v-u))<U//8:
        stats[6]+=1
        if check(h,low,hi,u,v,192,True):return
        raise ArithmeticError(h,low,hi,u,v,depth,stats)
    if hi-low>5*(v-u):
        mid=(low+hi)//2
        prove(h,low,mid,u,v,depth+1)
        prove(h,mid,hi,u,v,depth+1)
    else:
        mid=(u+v)//2
        prove(h,low,hi,u,mid,depth+1)
        prove(h,low,hi,mid,v,depth+1)

def verify():
    assert S%6000==0 and R*500>=S and 10*A*W>TAIL*W+A*S
    print("Counters: boxes, repairs, passed pairs, pair ranges, single ranges, protected, fine")
    for h in range(2,12):
        for i in range(0,640,20):
            if (h-2)*A*W>W*(TAIL-i*U)+A*S:break
            prove(h,i*U,(i+20)*U,-200*U,TAIL+R)
        print("Passed h =",h,stats,gap,flush=True)
    print("Smallest positive test slack at least",gap,"/",S)

if __name__=="__main__":
    if not __debug__:raise ValueError("Please run with assertions enabled")
    verify()
