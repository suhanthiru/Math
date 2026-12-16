"""Qubit Gibbs slice for a maximally mixed two-dimensional Bob support."""
import numpy as np
from scipy.special import xlogy
from scipy.optimize import minimize

def f(u):
    u=u.clip(-1.,1.)
    return (xlogy(1+u,1+u)+xlogy(1-u,1-u))/2
def fields(b,s):
    k=np.hypot(b,s).clip(1.e-20)
    r=np.tanh(k)
    return b*r/k,s*r/k,2*np.exp(-k)/(1+np.exp(-2*k)),f(r)-f(s*r/k)-b*b*r/k
def find(b,z):
    # Z-coordinate of spin with X-field b, Z field unknown
    b,z=np.broadcast_arrays(np.asarray(b,float),np.asarray(z,float))
    l=np.arctanh(z.clip(-1.+1.e-15,1.-1.e-15))
    s=np.hypot(l,b*z/np.sqrt((1-z*z).clip(1.e-18)))*np.sign(z)
    for _ in range(16):
        x,w,a,g=fields(b,s)
        k=np.hypot(b,s).clip(1.e-20)
        ds=(b*b*np.tanh(k)/k+s*s*a*a)/(k*k)
        s+=np.clip((z-w)/ds.clip(1.e-30),-6.,6.)
    return fields(b,s)
def gauge(b,z,v):
    x,t,a,g=find(b,z)
    r,u,c,f1=find(b,z+v)
    s,w,d,f2=find(b,z-v)
    A=np.sqrt(1+c);B=np.sqrt(1+d)
    k=(r-s)/2
    h=(u/A+w/B)/4
    j=(u/A-w/B)/4
    e1=(A-B+r/A-s/B)/4
    e2=(A-B-r/A+s/B)/4
    J=((1-x)**2*e1**2+(1+x)**2*e2**2)/2
    L=(f1+f2)/2-g
    return k,L,h,j,J,e1,e2,x,r,s,np.maximum(abs(w-z+v),abs(u-z-v))
def main():
    rng=np.random.default_rng(883)
    n=100000
    b,z,v=rng.random((3,n))
    b=.02+b*3
    z=.0005+z*.998
    v=(1-z)*(.002+v*.998)
    k,L,h,j,J,e1,e2,x,r,s,err=gauge(b,z,v)
    print('maximum residual',max(err),sum(err>1.e-8))
    for Q in [h*h,(h*h-j*j)**2/(8*(h*h+j*j))+h*h,h*h+J,(h*h-j*j)**2/(8*(h*h+j*j))+h*h+J]:
        m=k*k/(Q*L).clip(1.e-18)
        for filt in [x<1.,x<=z,v<=z,x+z<1.]:
            n=np.argmax(m*(filt & (L>1.e-10)&(err<2.e-11)))
            print('max',m[n],sum((m>32)&filt&(L>1.e-10)),[round(float(a[n]),7) for a in (b,z,v,x,r,s,h,j,J,L,k,e1,e2)],flush=True)
if __name__=='__main__':main()
