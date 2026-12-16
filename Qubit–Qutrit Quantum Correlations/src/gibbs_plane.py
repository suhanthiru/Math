"""Projected odds ratios for Gibbs states of two qubits with coupled axes."""
import numpy as np
from xcurvature import susceptibility
from scipy.optimize import minimize
from scipy.special import logsumexp

def values(a,d,t,b):
    v=np.sqrt(1-b*b)
    u=a+d;w=a-d;z=t*v
    L=np.hypot(u,z);M=np.hypot(w,z)
    m=abs(b*t)+np.maximum(L,M)
    p=np.exp(b*t+L-m);q=np.exp(b*t-L-m);l=np.exp(-b*t+M-m);j=np.exp(-b*t-M-m)
    D=p+q+l+j
    A=(p-q)/(D*L.clip(1.e-100));B=(l-j)/(D*M.clip(1.e-100))
    r=A*u+B*w;s=A*u-B*w
    g=(p+q-l-j)/D;c=z*(A+B);k=z*(B-A)
    return r,s,g,c,k
def slope(w,t,b):
    r,s,g,c,k=w
    x=r/np.sqrt(2);y=b*s
    h=(b*g+np.sqrt(1-b*b)*c)/np.sqrt(2)
    return np.log((((1+h)**2-(x+y)**2)/((1-h)**2-(x-y)**2)).clip(1.e-14))/(2*np.sqrt(2)*t)
def experiment():
    rng=np.random.default_rng(347)
    for b in [np.sqrt(1/3),np.sqrt(2/3),.5,.55]:
        v=rng.normal(size=(3,200000))
        v[0]*=1.8;v[1]*=.9;v[2]=abs(v[2])*2
        w=values(*v,b)
        for mode in [0,1]:
            y=slope(w,v[2],b) if mode==0 else susceptibility(w,b)
            p=np.nanargmax(y);print(float(b),mode,sum(y>1.+1.e-8),y[p],v[:,p].tolist(),flush=True)
            def fun(u):
                w=values(*u,b)
                return -slope(w,u[2],b) if mode==0 else -susceptibility(w,b)
            q=minimize(fun,v[:,p],method='L-BFGS-B',bounds=[(-8.,8.),(-8.,8.),(.01,10.)],options=dict(ftol=1.e-14))
            print(q.x,-q.fun,flush=True)
if __name__=='__main__':experiment()
