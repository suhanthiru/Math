"""Seeded checks of the norm and midpoint identities in plane-separation.md."""
from math import sqrt
from fractions import Fraction as F
import numpy as np
from numpy.linalg import norm,svd
from check_signed4 import sums,q

def check():
    v=F(3,4)
    assert (1-v)**2/(1+v*v)==F(1,25)
    assert F(1,2)<F(3,4)**2
    assert F(1,400)/2/F(7,4)==F(1,1400)
    assert 15*15-1==16*14
    rng=np.random.default_rng(902)
    def iso(n,k):
        return np.linalg.qr(rng.standard_normal((n,k))+1j*rng.standard_normal((n,k)))[0]
    err=0.
    for j in range(120):
        U0=iso(81,4)
        angle=np.sort(rng.uniform(0,np.pi/2,size=2))
        if j%10==0:angle[:]=0
        if j%10==1:angle[:]=np.pi/2
        U=U0[:,:2]
        V=U*np.cos(angle)+U0[:,2:]*np.sin(angle)
        W=U*np.cos(angle/2)+U0[:,2:]*np.sin(angle/2)
        a,b=np.sort(rng.random(2))[::-1]
        a,b=np.array([a,b])/norm([a,b])
        B=iso(2,2)@np.diag([a,b])@iso(2,2)
        C=U@B@V.conj().T;X=W@B@W.conj().T
        z=X-U@(U.conj().T@X)
        z=z-z@V@V.conj().T
        e=np.sin(angle[-1]/2)**2
        ip=np.vdot(C,X)
        err=max(err,abs(ip.imag),abs(svd(C,compute_uv=False)[0]-a))
        assert ip.real>=1-e-1.e-12 and norm(z)<=e+1.e-12
        assert svd(z,compute_uv=False).sum()<=e*(a+b)+1.e-12
        x,y=[(1+2*q(.5,sums(t)))/3 for t in (X,C)]
        assert abs(ip)<=sqrt(x*y)+sqrt((1-x)*(1-y))+1.e-12
        u,t=svd(W.conj().T@C@W,compute_uv=False)
        assert abs(ip)<=a*u+b*t+1.e-12
        if t>=u/15:
            aa,bb=15*u-t,15*t-u
            ref=(15*(u*u+t*t)-2*u*t)/14
        else:
            aa,bb=1.,0.
            ref=16*u*u/15
        ell=16*(aa*u+bb*t)**2/(15*(aa*aa+bb*bb)+2*aa*bb)
        err=max(err,abs(ell-ref))
        assert ell>=16*(a*u+b*t)**2/(15+2*a*b)-1.e-12
    assert err<1.e-11
    print('seed',902,'configurations',j+1,'largest identity error',err,'angle floor',F(1,1400))
if __name__=='__main__':check()
