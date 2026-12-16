"""Independent Arb check for the Gibbs-plane calculation.

This program regenerates a different partition from scratch, with no stored
tree, fixed-point arithmetic, or code from check_plane.py.  In the middle
region it compares the two unnormalized probability products directly
after multiplication by exp(-2U).
"""
from flint import arb,ctx
from functools import lru_cache

def verify(k):
    d=(arb(k)/6).sqrt()
    l=(arb(3-k)/6).sqrt()
    a=1/arb(2).sqrt()
    b=(arb(k)/3).sqrt()
    z=arb(0)
    cp=(a-b)**2;cm=(a+b)**2
    def H(t):
        if t==0:return arb(1)
        return t.sinh()/t
    def mult(t):
        if t==0:return arb(2)
        return 4*t/(2*t).expm1()
    def small(lo,hi):
        u=lo.union(hi)
        C=(l*u).cosh()
        V=H(l*lo).union(H(l*hi))
        W=mult(lo).union(mult(hi))
        # Derivative of the even part when C_i and sinhc(L_i)
        # increase in the ratio 1:t, other pair held at C,V.
        for s in [1,-1]:
            p=(s*d*u).exp();q=(-s*d*u).exp()
            g=1-s*d;h=1+s*d
            for t in [arb(0),arb(1)/3]:
                linear=(2*p*p*l*l*(C-g*u*V)*(1-g*u*t)+
                     2*(g-l*l*u*t)*(h*C-l*l*u*V)-
                     W*l*l*(2*s*d*u*p*p*V*t+p*(p+q)*(V+C*t)) - C/3)
                if not linear>0:return False
            # interval evaluation, split the increment slope into 8 cells
            for j in range(8):
                t=arb(j).union(arb(j+1))/24
                if not ((1-g*u*t)**2-W*t*(1+s*d*u*t))>0:return False
        # Lower bound on the mixed coefficient by monotonicity.
        return 2*(1-d-l*l*u/3)*(1+d-l*l*u/3)-W*l*l*2/3-arb(1)/3>0
    stack=[(arb(0),arb(1),0)]
    n=0
    while stack:
        a0,a1,dep=stack.pop()
        if small(a0,a1):n+=1;continue
        if dep>30:raise ArithmeticError('small check stalled')
        m=(a0+a1)/2
        stack.extend([(a0,m,dep+1),(m,a1,dep+1)])
    print('d^2 =',k,'/ 6, adaptive small cells:',n,flush=True)

    @lru_cache(None)
    def constants(x,y):
        u=arb(x).union(arb(y))
        P=(2*d*u).exp()
        T=(-2*u).exp()
        J=P*(cp-T*cm)+(cm-T*cp)/P
        return u,l*arb(x),P,T,J
    @lru_cache(None)
    def f(s):
        r=arb(s)
        return r.cosh(), r.tanh()/r if s!=0 else arb(1), r.tanh()**2

    def mid(v):
        x,y,t,h,p,q=v
        u,m,A,T,J=constants(x,y)
        if arb(h)<m or arb(q)<m:return True
        def col(i,j,sign):
            C,r,_=f(i)
            D,w,W=f(j)
            if not arb(i)>m:
                C=m.cosh()
                r=m.tanh()/m
            R=l*u*r.union(w)
            Y=(W-(m*w)**2).max(z).sqrt()
            g=1-sign*d
            e=1+sign*d
            diff=((l-g*R).abs_lower()**2-T*(l+e*R)**2)
            return C.union(D),R,Y,diff
        c,r,X,G=col(t,h,1)
        e,s,Y,K=col(p,q,-1)
        # Mixed terms of p_+- p_-+ and p_++ p_-- share the field-product
        # term. Its worst sign gives -|a^2-b^2| X Y.
        prod=((1-d-l*r)*(1+d-l*s)-abs(a*a-b*b)*X*Y).max(z)
        mixed=(1-T)*prod-2*l*T*(r+s)
        return J+(A*c*c)*G+(e*e/A)*K+2*c*e*mixed>0

    # Integers and dyadic midpoints below are exact in binary64 up to the
    # checked depth. We also verify that every split is strictly internal.
    stack=[((1.,12.,0.,48.,0.,48.),0)]
    n=0;high=0
    while stack:
        v,dep=stack.pop()
        if mid(v):
            n+=1;high=max(high,dep)
            continue
        if dep>95:raise ArithmeticError(('stalled',v))
        limits=[(v[i+1]-v[i])*(5 if not i else 1) for i in [0,2,4]]
        j=2*limits.index(max(limits))
        m=.5*(v[j]+v[j+1])
        if not v[j]<m<v[j+1]:raise ArithmeticError('bad midpoint')
        stack.append((v[:j]+(m,)+v[j+1:],dep+1))
        stack.append((v[:j+1]+(m,)+v[j+2:],dep+1))
    print('independent middle cells',n,'max depth',high,flush=True)

if __name__=='__main__':
    ctx.prec=144
    for j in (1,2):verify(j)
    print('VERIFIED')
