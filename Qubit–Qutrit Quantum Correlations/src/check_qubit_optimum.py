"""Global sharp CQC deficit, first check (Arb, not a search).
Run in the distribution root. The common inputs are just rational
test points. The support lines use convexity of K proved separately.
"""
import json
from pathlib import Path
from flint import arb, ctx
from fractions import Fraction

def need(x,s):
    if not x: raise AssertionError(s)

def f(x):
    return ((1+x)*(1+x).log()+(1-x)*(1-x).log())/2

def B(l):
    return f(l/arb(2).sqrt())-2*f(l/2)

def hess(l,s):
    dt=(2*s-l*l).sqrt()
    u=(l+dt)/2
    v=(l-dt)/2
    T=s.sqrt().atanh()/s.sqrt()
    A=(u.atanh()-v.atanh())/dt
    c=A-1/(1-u*u)
    d=A-1/(1-v*v)
    ll=(v*v*c+u*u*d)/(dt*dt)
    ls=-(v*c+u*d)/(2*dt*dt)
    ss=(c+d)/(4*dt*dt)+(1/(1-s)-T)/(4*s)
    return ll-(1/(1-l*l/2)-1/(1-l*l/4))/2,ls,ss,(T-A)/2

def slope(u,v):
    need(0<v<u and u*u+v*v<1,'support inside')
    l=u+v
    s=u*u+v*v
    a=(u.atanh()-v.atanh())/(u-v)
    return f(s.sqrt())-f(u)-f(v),v*a-v.atanh(),(s.sqrt().atanh()/s.sqrt()-a)/2

def check(d):
    data=json.loads(Path("inputs/qubit-optimum.json").read_text(encoding="utf-8"))
    need(sum(Fraction(8,9)**j/(2*j+1) for j in range(12))>Fraction(9,5),'tail')
    m=arb("0.01619354057")
    need(B(arb(1))<m,'small sum')
    pos=3000000000
    need(data['ell_scale']==pos and data['bias_scale']==10**14,'scales')
    skipped=False
    for i,j,a,b in data['supports']:
        if pos==3111750000 and not skipped:
            pos=3111810000
            skipped=True
        need(pos==i<j,'coverage')
        pos=j
        u,v=arb(a)/10**14,arb(b)/10**14
        k,p,q=slope(u,v)
        l=u+v
        s=u*u+v*v
        for r in (i,j):
            y=arb(r)/3000000000
            for z in [arb(1),l*y-l*l/2]:
                need(B(y)-k-p*(y-l)-q*(z-s)<m,'tangent bound')
    need(skipped and pos==4000000000,'complete coverage')
    print('support lines verified',len(data['supports']))
    L0,L1=arb('1.03725'),arb('1.03727')
    S0,S1=arb('0.99064'),arb('0.99070')
    for i in range(d):
        l=(L0+i*(L1-L0)/d).union(L0+(i+1)*(L1-L0)/d)
        need(hess(l,S0)[3]<0<hess(l,S1)[3],'stationary bracket')
        for j in range(d):
            s=(S0+j*(S1-S0)/d).union(S0+(j+1)*(S1-S0)/d)
            ll,ls,ss,_=hess(l,s)
            # stronger than positive definiteness, for localization
            need(ll>arb(1)/2 and (ll-arb(1)/2)*(ss-arb(1)/2)>ls*ls,'curvature')
    print('K-B Hessian > 1/2 and opposite derivative signs on rectangle',d,d)
    u,v=arb(data['u']),arb(data['v'])
    l=u+v
    s=u*u+v*v
    need(L0<l<L1 and S0<s<S1,'inside')
    k,p,q=slope(u,v)
    r=l/arb(2).sqrt()
    loss=B(l)-k
    dl=r.atanh()/arb(2).sqrt()-(l/2).atanh()-p
    need(abs(dl)+abs(q)<arb('1e-47'),'gradient')
    lo=arb('0.01619354058275552281298703035652975318427147929547')
    hi=arb('0.01619354058275552281298703035652975318427147929548')
    need(m<lo<loss and loss+dl*dl+q*q<hi,'optimality interval')
    print('rational pair lower bound via exact expression',loss)
    print('residual bound',abs(dl)+abs(q))
    # Independent construction as a physical 2 x 4 state, retaining the
    # known kernel. Its nonzero eigenvalues are (1 +/- sqrt(s))/4 twice.
    chi=f(s.sqrt())-f(r)
    J=(f(u)+f(v))/2-f(l/2)
    need(chi>0 and J>0 and lo<2*J-chi<hi,'branch construction')
    print('I(A:B), I_Q=I_R',chi,J)

if __name__=='__main__':
    for ctx.prec in (224,336): check(16)
