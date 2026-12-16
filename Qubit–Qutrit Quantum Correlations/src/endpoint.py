"""Reproduce the analytic comparison pairs, including very small priors.
The theorem establishes optimality for sufficiently small p, with no numerical
threshold. At finite p these computations only assert feasible upper bounds.
"""
import mpmath as mp
from cqc import *
def ent(q):
    return -mp.fsum(x*mp.log(x) for x in [q,1-q] if x!=0)
def presentation(p):
    u=mp.sqrt(mp.mpf(1)/3);v=mp.sqrt(mp.mpf(2)/3)
    b=1-p;l=mp.log(2)
    M=p*b/(1+mp.sqrt(1-2*p*b))
    chi=ent(M);Z=ent(b/2)-b*l;U=ent(p/2)-p*l
    def gap(t,der=False):
        s=mp.sin(t);c=mp.cos(t)
        y=u*c+v*s
        a=p*(1-y*y);d=p*s*s
        if der:
            du=2*y*(v*c-u*s)
            return (-du*mp.log(2*(a+b)/(2*a+b))+
                    s*c*mp.log((d+b)**2/(d*(d+2*b))))
        return chi-Z-U+(a+b)*ent(b/(2*(a+b)))-b*l+(d+b)*ent(d/(2*(d+b)))-d*l
    lo=mp.mpf(0);hi=mp.acos(u)
    for _ in range(235):
        t=(lo+hi)/2
        if gap(t,True)>0:hi=t
        else:lo=t
    return t,gap(t),gap(0)
def pair(t):
    r=unit([1.,1.,1.])
    h=unit([2.,-1.,-1.])
    return np.cos(t)*r+np.sin(t)*h,unit([0.,1.,-1.])
def report():
    print('p, theta, G, G/p, L theta, L(2 log(2)/3 - G/p), G(0)/p')
    for s in ['0.5','.35','.2','.08','.01','1.e-4','1.e-6','1.e-12','1.e-30',
              '1.e-100','1.e-300','1.e-1000']:
        mp.mp.dps=max(90,70+int(-mp.log10(mp.mpf(s))))
        p=mp.mpf(s);L=-mp.log(p)
        t,g,h=presentation(p)
        if p>=mp.mpf('1.e-6'):
            r=two(float(p),ket(2),unit([1.,1.]),*pair(float(t)))
            if abs(info(r)['gap']-g)>1.e-13:raise ArithmeticError('state mismatch')
        print(s,*[mp.nstr(x,16) for x in [t,g,g/p,t*L,L*(2*mp.log(2)/3-g/p),h/p]])
    print('limits',*[mp.nstr(x,16) for x in [2*mp.log(2)/3,2*mp.sqrt(2)*mp.log(2)/3,
                                               4*mp.log(2)**2/9]])
if __name__=='__main__':report()
