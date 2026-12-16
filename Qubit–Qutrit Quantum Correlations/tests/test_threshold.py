"""Regression tests for the two threshold branches and the comparison rays."""
import numpy as np
import mpmath as mp
import check_threshold,check_uniform,dual_rate,angles,cross_reflect
from fractions import Fraction as Q
from cqc import (fourier,unit,ket,proj,info,two,random_vec)
from endpoint import presentation,pair
def test_scalar_certificates():
    d=check_threshold.exact()
    assert Q(12152295,10**8)<d.l<=d.r<Q(12152297,10**8)
    t=check_uniform.verify()
    assert sum(j>0 for r in t for j in r)==106
    assert min(j for r in t for j in r if j>0)==Q(18711,1310720)
def slope(p,q,t):
    return np.maximum(0.,(1-t)*p-(1+t)*q).sum()/2
def K(u,v,t):
    r=fourier(3).conj().T
    return slope(abs(u)**2,abs(v)**2,t)+slope(abs(r@v)**2,abs(r@u)**2,t)
def H(t):
    return np.maximum(np.sqrt(2/3),(.5+.5*np.sqrt((1+2*t*t)/3)))-t
def test_opposite_thresholds():
    grid=np.r_[np.linspace(0,1,41),np.sqrt(3)-np.sqrt(2)]
    rng=np.random.default_rng(273548)
    for t in grid:
        for i in range(80):
            u,v=np.linalg.qr(random_vec(rng,(3,2)))[0].T
            assert K(u,v,t)<=H(t)+2.e-13
        for q in np.eye(3):
            for r in fourier(3).T:
                if t<=np.sqrt(3)-np.sqrt(2):
                    u,v=np.linalg.eigh(proj(q)-proj(r))[1][:,[2,0]].T
                else:
                    u=np.linalg.eigh((1-t)*proj(q)+(1+t)*proj(r))[1][:,2]
                    v=np.linalg.eigh(proj(q)+proj(r))[1][:,0]
                assert abs(np.vdot(u,v))<1.e-13
                assert abs(K(u,v,t)-H(t))<1.e-13
def test_endpoint_expansion():
    with mp.workdps(110):
        for s in ['0.5','0.01','1.e-6','1.e-60']:
            p=mp.mpf(s)
            t,g,h=presentation(p)
            assert g<h and g>mp.mpf('.25663355')*p*(1-p)
            if p>mp.mpf('1.e-9'):
                y=two(float(p),ket(2),unit([1.,1.]),*pair(float(t)))
                assert abs(g-info(y)['gap'])<2.e-13
        assert abs((-mp.log(p))*(2*mp.log(2)/3-g/p)-4*mp.log(2)**2/9)<.019
def test_dual_and_rotated_gradients():
    dual_rate.check()
    angles.verify()
    cross_reflect.verify()
