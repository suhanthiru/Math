"""Exact constants and independent complex checks for explicit-thickness.md."""
from fractions import Fraction as F
from itertools import permutations
from functools import reduce
import numpy as np

def constants():
    assert 2*F(13,16)>1+F(1,2)/F(13,16)
    assert 2*F(13,16)*F(3,16)==F(39,128)
    assert F(3,14)*F(39,128)**2>=F(8,405)
    f=lambda d:d*(1-4*d*d)**2/(8*(1-d))
    assert min(map(f,[F(1,6),F(3,10)]))==F(8,405)
    assert F(10*6,10*21)==F(2,7)
    assert F(2,7)/4/4/3==F(1,168)
    assert F(2,5)/4==F(1,10)
    assert F(10,168)/9==F(5,756)
    assert F(5,756)*F(8,405)/2==F(1,15309)
    assert F(1,15309)/2150==F(1,32914350)
    print('exact rational constants passed, coefficient',F(1,32914350))

def outer(v):return v@v.conj().T
def norm2(x):return np.vdot(x,x).real
def swap(x,i,p):
    Y=x.reshape(3,3,2,3,3,2,3,3,2)
    u=list(range(9))
    for j,k in enumerate(p):u[i+3*j]=i+3*k
    return Y.transpose(u).reshape(x.shape)
def odd(p):return sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2
def avg(x,i,sign=1):return sum(sign**odd(p)*swap(x,i,p) for p in permutations(range(3)))/6
def mean(x,i):
    S=avg(x,i);A=avg(x,i,-1)
    return (2/5)*S+.25*(x-A-S)
def entropy(X):return np.trace(X).real**2-norm2(X)
def marginal(x,axes):
    axes=list(axes)+[i for i in range(x.ndim) if i not in axes]
    z=x.transpose(axes).reshape(6,-1)
    return outer(z)

def compare(a,i):
    u=a.transpose((i,(i+1)%3,(i+2)%3,3)).reshape(3,18).T
    T,s,V=np.linalg.svd(u,full_matrices=False)
    x=T.T.reshape(3,3,3,2)
    X=np.einsum('i,j,k->ijk',*T.T)
    w=sum((-1)**odd(p)*X.transpose(p) for p in permutations(range(3)))/np.sqrt(6)
    assert abs(norm2(w)-1.)<1.e-10
    w0=w-avg(w,0,-1)
    delta=norm2(w0-avg(w0,1,-1))
    EF=np.vdot(w,mean(mean(w,0),1)).real
    sj=entropy(marginal(x/np.sqrt(3),(1,3)))
    sk=entropy(marginal(x/np.sqrt(3),(2,3)))
    assert EF>=sj*sk/168-1.e-10 and EF<=delta/10+1.e-10
    a0=u.T.reshape(3,3,3,2)
    t=entropy(marginal(a0,(1,3)))*entropy(marginal(a0,(2,3)))
    b=(s[1]/s[0])**2*t
    d=delta*np.prod(s)**2
    nu=2*s[2]**2
    assert d>=5/756*(nu/2)*b-1.e-10
    return d,b,nu

def check():
    rng=np.random.default_rng(366256)
    vals=[]
    worst=10.
    for trial in range(60):
        g=rng.normal(size=(27,2))+1j*rng.normal(size=(27,2))
        if trial%3==1:g[18:]*=.003
        if trial%3==2:
            h=rng.normal(size=(9,1))+1j*rng.normal(size=(9,1))
            g=np.kron(h,np.eye(3,2))+.002*g
        a=np.linalg.qr(g)[0].reshape(3,3,3,2)/np.sqrt(2)
        d,b,nu=np.array([compare(a,i) for i in range(3)]).T
        assert max(b)>=8/405-1.e-10
        assert max(d)>=min(nu)/15309-1.e-10
        worst=min(worst,max(d)/min(nu))
    print('60 complex frames, 180 site decompositions passed. Minimum sampled max d / min nu',worst)
if __name__=='__main__':
    constants()
    check()
