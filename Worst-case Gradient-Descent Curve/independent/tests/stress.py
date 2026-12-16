"""Independent exact stress tests for the second proof.

The Lean theorems are universal. This script instead attacks the formulas
as typeset, in particular signs, exponents and the suppressed scale h/L.
No CAS, SDP solver or Lean installation is needed.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Assertions are required")
totals=Counter()
zero=(Q(0),Q(0),Q(0))


def G(q,n):
    return sum((q**j for j in range(n)),Q(0))


def A(p,r,n):
    return 1+(1+r)*sum((p**(-j) for j in range(1,n+1)),Q(0))


def P(k,h,n):
    p=1-k*h
    D=p**n+h*G(p,n)
    assert D==1+(p+h-1)*G(p,n)>=1
    assert k*D==1-(1-k)*p**n
    w=p**n/D
    if not k:
        assert w==1/(1+n*h)
    elif not p and n:
        assert w==0
    else:
        assert (k-1+p**(-n))*p**n>0
        assert w==k/(k-1+p**(-n))
    if p>0:
        assert w==1/A(p,h-1,n)
    elif n:
        assert abs(w)<=abs(1-h)**n
    return w


def U(p,x,y):
    return x[1]-y[1]-(1-p)*(x[0]-y[0])


def V(r,x,y):
    return (1+r)*(x[0]-y[0])-(x[1]-y[1])


def I(p,r,x,y):
    d=x[0]-y[0]
    return (p+r)*(2*(x[2]-y[2]-y[1]*d)-(1-p)*d*d)-U(p,x,y)**2


def clip_instance(k,h,n,tau,L,z,s):
    # Direct evaluation of the unscaled objective at unscaled iterates.
    x=z+s
    mu=k*L
    step=h/L
    jets=[]
    for i in range(n+1):
        d=x-s
        v=max(-tau,min(tau,d))
        grad=mu*d+(L-mu)*v
        f=mu*d*d/2+(L-mu)*(d*v-v*v/2)
        jets.append((d,step*grad,step*f))
        x-=step*grad
    return jets,grad


def check_case(k,h,n,index):
    # Include the equal-curvature extension and both zero powers.
    p=1-k*h
    r=h-1
    a=P(k,h,n)
    q=abs(r)**n
    rate=max(a,q)
    assert 0<=rate<=1
    if n==0 or h==0 or h==2:
        assert rate==1
    if k==1:
        assert rate==q
    totals["parameter_triples"]+=1
    totals["p_negative" if p<0 else "p_positive" if p>0 else "p_zero"]+=1
    totals["tie" if a==q else "progress" if a>q else "quadratic"]+=1
    L=[Q(11,3),Q(1,1000),Q(1711),Q(1)][index%4]
    z=[Q(-91,37),Q(1,29),Q(7,8)][index%3]
    s=Q(109-index%23,7)
    zl=[z,Q(0)] if index%8==0 else [z]
    for v in zl:
        for label,c in ([("oscillating",Q(1)),("progress",a)] if p>0
                        else [("oscillating",Q(1))]):
            pts,grad=clip_instance(k,h,n,c*abs(v),L,v,s)
            hit=q if label=="oscillating" else a
            assert abs(grad)==L*abs(v)*hit<=L*abs(v)*rate
            assert pts[0][0]==v
            if label=="progress":
                assert pts[-1][0]==a*v
            if label=="oscillating":
                assert pts[-1][0]==(-r)**n*v
            totals["direct_runs"]+=1
            if h and k<1:
                for j in range(n):
                    assert pts[j+1][0]==pts[j][0]-pts[j][1]
                # Scale check against the usual, uncleared interpolation formula.
                b=p+r
                gamma=h/L
                mu=L*k
                pairs=pts+[zero]
                for x,y in product(pairs,repeat=2):
                    dx=x[0]-y[0]
                    dg=(x[1]-y[1])/gamma
                    raw=(x[2]-y[2]-y[1]*dx)/gamma-(mu*dx**2+
                         (dg-mu*dx)**2/(L-mu))/2
                    assert I(p,r,x,y)==2*gamma**2*(L-mu)*raw>=0
                    totals["ordered_scale_checks"]+=1
    if p>0 and a>=q and h>0 and k<1:
        eta=h/2
        b=p+r
        bad=[]
        for j in range(n+1):
            x=A(p,r,n-j)-eta*p**j
            bad.append((x,(1-p)*x+b,(1-p)*x*x/2+b*(x-Q(1,2))))
        for j,t in enumerate(bad):
            assert I(p,r,zero,t)==0 and I(p,r,t,zero)==2*b*b*(t[0]-1)
            assert all(I(p,r,t,u)==0 for u in bad)
            if j<n:
                assert bad[j+1][0]==t[0]-t[1] and I(p,r,t,zero)>0
            else:
                assert I(p,r,t,zero)<0
        assert A(p,r,n)*bad[-1][1]-h*bad[0][0]==eta*b*p**n>0
        assert abs(bad[-1][1])>h*abs(bad[0][0])*rate
        totals["single_failed_edge"]+=1


def cases():
    eps=Q(1,2**22)
    for k,n in product([Q(0),eps,Q(1,8),Q(1,4),Q(1,2),Q(3,4),1-eps,Q(1)],
                       [0,1,2,3,6,13]):
        seq={Q(0),eps,Q(1,3),Q(1),Q(4,3),Q(3,2),Q(19,10),2-eps,Q(2),2/(1+k)}
        if 2*k>=1:
            seq.add(1/k)
        if n and k<1:
            # Enclose the nontrivial crossing. No root finder is trusted.
            left,right=Q(1),Q(2)
            for _ in range(30):
                m=(left+right)/2
                if P(k,m,n)>(m-1)**n:
                    left=m
                else:
                    right=m
            assert P(k,left,n)>(left-1)**n and P(k,right,n)<=(right-1)**n
            assert right-left==Q(1,2**30)
            seq.update([left,right])
            totals["switch_brackets"]+=1
        for h in sorted(seq):
            yield k,h,n
    # Rational switches with strong convexity supplied directly.
    for r in [Q(1,7),Q(1,3),Q(2,5)]:
        for n,p in [(1,r*(1+r)/(1-r)),(2,r/(1-r))]:
            assert r<p<=1
            k=(1-p)/(1+r)
            assert P(k,1+r,n)==r**n
            yield k,1+r,n


def missing_row(p,r,n,j):
    # j = n+1 labels the minimizer. Make every test with a different
    # starting vertex pass. Force the final gradient to be large at x0=0.
    nu=(1-p+1+r)/2
    if nu==1:
        nu=(1-p+2*(1+r))/3
    assert 1-p<nu<1+r and nu!=1
    t=1-nu
    M=(Q(2*10**5)/abs(t)**n)/nu
    Z=[]
    x=Q(0)
    for i in range(n+1):
        if j==n+1:
            g=nu*(x-M)
            f=nu*(x-M)**2/2
        elif i==j:
            g=M
            f=Q(0)
        else:
            g=nu*x
            f=nu*x*x/2
        Z.append((x,g,f))
        x-=g
    Z.append(zero)
    C=1+max(abs(I(p,r,y,Z[j])) for y in Z)/(2*(p+r))
    if j==n+1:
        Z=[(x,g,f+C) for x,g,f in Z[:-1]]+[zero]
    else:
        x,g,f=Z[j]
        Z[j]=(x,g,-C)
    assert Z[-1]==zero and Z[0][0]==0 and abs(Z[n][1])>=10**5
    for i in range(n):
        assert Z[i+1][0]==Z[i][0]-Z[i][1]
    for i in range(n+2):
        if i!=j:
            assert all(I(p,r,Z[i],y)>=0 for y in Z)
    assert any(I(p,r,Z[j],y)<0 for y in Z)
    totals["missing_rows"]+=1


def th(p,r,i):
    a=A(p,r,i)
    t=r**(-i)
    return (a-t)/(a+t)


def coefficient_tests(p,r,i):
    a=A(p,r,i)
    t=r**(-i)
    c=A(p,r,i+1)
    d=r**(-i-1)
    H=1+r
    b=p+r
    s=(a-1)/H
    u=th(p,r,i)
    w=p**(-i-1)
    assert p*c==a+b and r*d==t and c==a+H*w
    assert p*w==1+(1-p)*s and p**i*s==G(p,i)
    assert p*(c-d)==a-t+b-(p-r)*d
    E=t-1-(1-r)*s
    assert E==(1-r)*sum((r**(-k)-p**(-k) for k in range(1,i+1)),Q(0))
    assert (a-1)*(a+t)-(c-1)*(a-t)==H*(2*r*s*(d-w)+w*E)
    assert (t-1)*(a+t)-(d-1)*(a-t)==H*d*E
    if 0<r<p and r<1 and a>=t:
        assert 0<=u<1 and d>=w>0 and E>=0
        assert u*(1+t)<=1+d and u*(a-1)<=c-1
        assert u*(c-1)<=a-1 and u*(d-1)<=t-1
        totals["margin_checks"]+=1
    totals["coefficient_checks"]+=1


def transition(p,r,i,row,formal=None):
    # Scalar coordinates. The rows recover every coefficient of total
    # degree <= 2 in the eight independent coordinates for fixed p,r,i.
    x,g,h,v,y,k,f,e=row
    X=(x,g,f)
    Y=(x-g,h,e)
    b=p+r
    H=1+r
    if formal is None:
        a=A(p,r,i)
        t=r**(-i)
        c=A(p,r,i+1)
        d=r**(-i-1)
        change=H*p**(-i-1)
        fk=Q(-1,3)
        q=p+Q(3,7)
        z=r+Q(5,9)
    else:
        c,d,fk,q,z=formal
        a=p*c-b
        t=r*d
        change=c-a
    Z=(y,k,fk)
    D=I(p,r,X,Y)
    E=I(p,r,Y,X)
    u=U(p,X,Y)
    w=V(r,X,Y)
    assert u==p*g-h and w==r*g+h
    l0=(1+d)*D+2*v*u
    m0=(c-1)*E+2*(v-(a-t)*g)*w
    v0=v+(1+d)*w
    assert 2*u*w==D+E
    assert v-(a-t)*g+(c-1)*u==v0-(c+d)*h
    assert (1+d)*I(p,r,X,Z)+2*v*U(p,X,Z)==l0+(1+d)*I(p,r,Y,Z)+2*v0*U(p,Y,Z)
    assert ((c-1)*I(p,r,Z,X)+2*(v-(a-t)*g)*V(r,X,Z)
            ==m0+(c-1)*I(p,r,Z,Y)+2*(v0-(c+d)*h)*V(r,Y,Z))
    lhs=4*b*(c-1)*(f-e)+2*(c-d*d)*h*h-2*(r*(c-a)+a-t*t)*g*g
    assert lhs==(2*(c-d)*v0*h-2*(a+t)*v*g+(c-1)*l0+(d-1)*m0)
    assert lhs==(2*change*(2*b*f-r*g*g)-4*b*((c-1)*e-(a-1)*f)
                 +2*(c-d*d)*h*h-2*(a-t*t)*g*g)
    assert b*(p*p*g*g-h*h)==p*(D+E)+(p-r)*u*u
    assert D+w*w+b*(1-r)*g*g==2*b*(f-e)
    assert H*(p*x*x-(x-g)**2)==I(p,r,zero,X)+2*b*f-r*g*g
    assert I(p,r,zero,X)+(H*x-g)**2==b*(H*x*x-2*f)
    assert H*I(p,r,X,zero)+(1-p)*(H*x-g)**2==b*(2*H*f-g*g)
    assert b*(H*H*x*x-g*g)==H*(I(p,r,zero,X)+I(p,r,X,zero))+(b+2*(1-p))*(H*x-g)**2
    assert b*I(p,z,X,Z)==(p+z)*I(p,r,X,Z)+(z-r)*U(p,X,Z)**2
    assert b*I(q,r,X,Z)==(q+r)*I(p,r,X,Z)+(q-p)*V(r,X,Z)**2
    if formal is None:
        totals["polarization_rows"]+=1


def rows(d=8):
    yield (Q(0),)*d
    for i in range(d):
        for sign in (-1,1):
            yield tuple(Q(sign*(i==j)) for j in range(d))
        for k in range(i):
            yield tuple(Q(j in (i,k)) for j in range(d))


def main():
    for j,(k,h,n) in enumerate(cases()):
        check_case(k,h,n,j)
    for p,r in [(Q(1),Q(-3,4)),(Q(1,5),Q(0)),(Q(1,4),Q(3,4)),
                (Q(0),Q(1)),(Q(-9,10),Q(99,100)),(Q(1),Q(1))]:
        for n in (0,1,2,3,7):
            for j in range(n+2):
                missing_row(p,r,n,j)
    points=[(Q(5,12),Q(1,4)),(Q(2,3),Q(2,5)),(Q(1),Q(4,5)),
            (Q(3,2),Q(1,2)),(Q(5),Q(19,20)),(Q(100),Q(999,1000)),
            (Q(1,4),Q(-1,8)),(Q(-1,4),Q(3,4)),(Q(1),Q(1))]
    assert len(list(rows()))==comb(8+2,2)
    for p,r in points:
        for i in (0,1,2,3,7,14):
            coefficient_tests(p,r,i)
            for x in rows():
                transition(p,r,i,x)
            totals["polarization_batches"]+=1
    print(json.dumps(dict(totals),sort_keys=True,indent=2))


if __name__=="__main__":
    main()
