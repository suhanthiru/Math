"""Explore convexity in correlations on an exchange-symmetric two-qubit plane."""
import numpy as np
from plane_rotations import params
from scipy.optimize import minimize

def susceptibility(w,b,method='inv'):
    r,s,g,c,k=w
    v=np.sqrt(1-b*b)
    # angular and radial
    zp=(r+s)/(1+g);up=(c-k)/(1+g)
    zm=(r-s)/(1-g);um=(c+k)/(1-g)
    def components(z,u):
        h=(z*z+u*u).clip(0.,1-1.e-14)
        delta=np.where(h>1.e-8,(1-np.sqrt(h)/np.arctanh(np.sqrt(h)))/h,1/3)
        if method=='third':delta=1/3
        # K=H^{-1}: 1-z^2-delta u^2, -(1-delta) z u, 1-u^2-delta z^2
        a=1-z*z-delta*u*u
        e=-(1-delta)*z*u
        f=1-u*u-delta*z*z
        # d_z fixed by g', d_u=e/a d_z + s'_u, energy d_z²/a+(s'_u)^2/(f-e²/a)
        return z*z/a,u-e*z/a,f-e*e/a
    A,B,C=components(zp,up);D,E,F=components(zm,um)
    # c' = [(B-E)g'+(1+g)Sp+(1-g)Sm]/2
    K=1/(1-g*g)+A/(2*(1+g))+D/(2*(1-g))
    resp=(b+v*(B-E)/2)**2/K+v*v*((1+g)*C+(1-g)*F)/2
    x=r/np.sqrt(2); y=s*b;p=(b*g+v*c)/np.sqrt(2)
    J=((1+y)/((1+y)**2-(x+p)**2)+(1-y)/((1-y)**2-(x-p)**2))/2
    return resp*J

if __name__=='__main__':
    rng=np.random.default_rng(2548)
    for m in ['inv','third']:
        v=rng.normal(size=(6,110000))
        w=params(v)
        for u in [np.sqrt(2/3),np.sqrt(1/3),.5,.6]:
            q=susceptibility(w,u,m)
            i=np.nanargmax(q)
            y=minimize(lambda x:-susceptibility(params(x),u,m),v[:,i],method='L-BFGS-B',bounds=[(-5.,5.)]*6)
            print(m,u,float(q[i]),sum(q>1.),float(-y.fun),[float(t) for t in params(y.x)],flush=True)
