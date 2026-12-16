"""Numerical change to the empty-set row of the four-point kernel.

All other rows use the same positive scaling. The first two pointwise
inequalities are checked again independently by a rational verifier.
"""
import numpy as np
from scipy.optimize import minimize
from tomar import *
from numpy.polynomial.polynomial import polyvander,polyder,polyroots,polyval

def fit(A,g,bits,P,H):
    A=np.array(A,dtype=np.float64)/(g*float(1<<bits))
    T=A[1:,1:];v=A[0,1:]
    L=np.linalg.cholesky(T);p=np.linalg.solve(L,v)
    inv=np.linalg.inv(T)
    m=A[0,0]
    S=1-float(F(int(P[1].coefficient(0)),H))
    f=np.zeros(21)
    for e,x in P[2].terms():
        assert not any(e[1:])
        f[e[0]]=float(F(int(x),H))
    print('scale denominator',S,'original',m,'max objective decrement at zero',m-np.dot(p,p))
    print('condition',np.linalg.cond(T),'pair values at ends',polyval([-1,.5],f))
    def trial(x):return (p+x)@(p+x)/(S-2*L[0]@x)
    idx=np.linspace(-1.,.5,1201)
    v0=trial(np.zeros_like(p))
    x=np.zeros_like(p)
    for rep in range(16):
        M=2*polyvander(idx,10)@L[1:]
        b=-polyval(idx,f)
        sc=np.linalg.norm(M,axis=1)
        M=M/sc[:,None];b=b/sc
        # Center a strongly convex quadratic using the current objective.
        r=trial(x)
        off=p+r*L[0]
        fac=max(.01,np.linalg.norm(off))
        res=minimize(lambda x:(off+x)@(off+x)/(2*fac),x,jac=lambda x:(off+x)/fac,method='SLSQP',
                     constraints=dict(type='ineq',fun=lambda x:b-M@x,jac=lambda x:-M),
                     options=dict(maxiter=240,ftol=2.e-14))
        x=res.x
        G=f.copy()
        G[:11]+=2*L[1:]@x
        roots=polyroots(polyder(G))
        ix=roots[(abs(roots.imag)<1.e-9)&(roots.real>-1)&(roots.real<.5)].real
        peak=max(polyval(np.r_[ix,-1,.5],G))
        print(rep,res.success,'objective',trial(x),'maximum',peak,'size',np.linalg.norm(x),flush=True)
        if abs(trial(x)-r)<1.e-12 and peak<1.e-13:break
        idx=np.unique(np.r_[idx,ix])
    if trial(x)>v0:return None
    for r in (0,.9,.999,.9999,.99999):
        w=v+r*(L@x)
        print(r,trial(x*r),w@inv@w/(S-2*r*L[0]@x))
    return v+.9999*(L@x)

def main(z,out=None):
    tags=[s[6:-4] for s in z.namelist() if s.startswith('dense_')]
    obj,P,H=make_kernel(z,256,tags)
    A,g=matrix(z,'0_0')
    w=fit(A,g,256,P,H)
    if w is None:raise ValueError('solver')
    print('trial row',list(map(float,w)))
    if out:
        import json
        Path(out).write_text(json.dumps([str(F.from_float(x)) for x in w]))
if __name__=='__main__':
    with zipfile.ZipFile(DEFAULT) as z:main(z,sys.argv[1])
