"""Controls for universal-sharp.md, Python 3 with assertions on and NumPy."""
from fractions import Fraction as F
from math import prod
from itertools import product
import numpy as np
from numpy.polynomial import Polynomial as Poly
import check_sharp_margin as m
from check_sharp_margin import eq,ge,normsq,iso,z,partial
from check_han_stability import H
def binom(x,k):
    return prod((x-j)/(j+1) for j in range(k))
def constants():
    for t,rho,K,lim in ((F(4427,25000),F(496,9313),F(1937606181,961),5000000),(F(6,47),F(1,370),F(680115990),1400000000)):
        assert rho==(8*t-1)/(8-t)
        c=1/rho-1
        assert K==4*c+2+616*((2*c+9)*(4*c+2)+16)
        assert 2*K<lim and 2*c<lim
        print('source',t,'rho',rho,'K',K,'z limit',F(1,lim))
    # Substitute w/(1+w)^theta into the series for each monomial f(w).
    count=0
    for theta in map(F,(F(9313,496),F(2097,25),F(370))):
        for j in range(7):
            for n in range(j,18):
                u=sum(binom(k*theta-1,k-j)*binom(-k*theta,n-k) for k in range(j,n+1))
                assert u==(theta-1)**(n-j)
                count+=1
    print('exact series coefficients',count)
def powers(C,dims):
    # Polynomial in normalized z. Locally S^Gamma=I+z(I-Omega)
    # and T^Gamma=D+z(I-Omega), Omega unnormalized.
    n=len(dims)
    N=prod(dims)
    X=C.reshape(dims*2).transpose([j for i in range(n) for j in (i,n+i)]).reshape([d*d for d in dims])
    def poly(diag):
        values=[X]
        for i,d in enumerate(dims):
            unit=np.eye(d).ravel()
            S=np.eye(d*d)-np.outer(unit,unit)
            B=np.diag(unit) if diag else np.eye(d*d)
            def apply(A,W):
                return np.moveaxis(np.tensordot(A,W,axes=(1,i)),0,i)
            q=[apply(B,V) for V in values]+[0.]
            for j,V in enumerate(values):
                q[j+1]=q[j+1]+apply(S,V)
            values=q
        return Poly([np.vdot(X,v).real for v in values])
    return poly(False),poly(True)
def trial(dims,k):
    N=prod(dims)
    h=k%len(dims)
    ix=np.indices(dims).reshape(len(dims),-1)
    j=np.count_nonzero(np.delete(ix,h,axis=0),axis=0)
    s=np.zeros(dims[h])
    s[:2]=[1.,[.0,.25,1.][k%3]]
    if k%5==0:s*=0.
    w=s.sum()
    v=s[ix[h]]
    Y=np.diag((j==0)*v)
    if k%5 in (0,1):
        C=(iso(N)*[1.,.71])@iso(N).conj().T
    elif k%5==2:C=Y.copy()
    else:
        B=np.eye(N)[:,np.flatnonzero(j==0)[:2]]
        r=.2 if k%5==3 else .001
        C=((B+r*iso(N))*s[:2])@(B+r*iso(N)).conj().T
    E=C-Y
    p=normsq(C)
    l=sum(np.linalg.svd(C,compute_uv=False)[:2])**2
    Q,R=powers(C,dims)
    QE,RE=powers(E,dims)
    L=Q-R
    discrep=L-(QE-RE)
    eq(discrep.coef,0)
    G=Q+Poly([-p,l-p])
    loss=H(C,dims)
    eq(G(0.),0.)
    eq(G.deriv()(0.),loss)
    ge(loss,0.)
    theta=9313/496
    c=theta-1
    def gap(z):
        V=np.ones(N) if w else np.zeros(N)
        if w:
            b=j>0
            V[b]=(-z)**j[b]*(1-v[b]/w)+(-z)**(j[b]-1)*v[b]/w
        return l-w*w-2*w*np.vdot(V,np.diag(E)).real
    for i in range(7):
        # Scale coefficients down by a positive binomial for numerical stability.
        coeff=sum(L.coef[a]*2**(-a)*binom(i*theta-1,i-a) for a in range(min(i+1,len(L.coef))))
        ge(coeff/binom(i*theta-1,i),0.)
    for z0 in (1/5000000,.0001,.01):
        t=z0/(1+z0)
        eq(Q(z0),partial(C,dims,[t]*len(dims))/(1-t)**len(dims))
        ge(16*z0*z0*normsq(E),abs(RE(z0)-RE(0.)-z0*RE.deriv()(0.)))
        b=(1-2*c*z0)/(1+2*z0)**theta
        ge(L(z0),(1-2*c*z0*(1-b))*L(0.)+b*z0*L.deriv()(0.))
        ge(gap(z0),(1-z0)*gap(0.))
        eq(G(z0),L(z0)+RE(z0)-(1+z0)*normsq(E)+z0*gap(z0))
        ge(G(z0),b*z0*loss-z0*((2*c+9)*(1-b)+16*z0)*normsq(E))
        if z0==1/5000000:ge(G(z0),z0*loss/2)
if __name__=='__main__':
    assert __debug__
    constants()
    n=0
    for dims in ((2,2),(3,3),(2,3,4),(5,3,2),(8,8),(9,3),(3,3,3,3)):
        for k in range(15):
            trial(dims,k)
            n+=1
    print('inputs',n,'maximum discrepancy or negative slack',m.worst)
    assert m.worst<1.e-10
    print('passed')
