"""CQC in nats. Basis columns, Alice-major Kronecker order, positive G is safe."""
from functools import lru_cache
import numpy as np
from scipy.special import xlogy

X = np.array([[0.,1.],[1.,0.]])
Y = np.array([[0.,-1j],[1j,0.]])
Z = np.diag([1.,-1.])
I2 = np.eye(2)

@lru_cache(None)
def fourier(d):
    j = np.arange(d)
    return np.exp(2j*np.pi*(np.outer(j,j)%d)/d)/np.sqrt(d)

@lru_cache(None)
def basis(m,n):
    return np.kron(fourier(m),fourier(n))

def ket(d,k=0):
    return np.eye(d)[:,k]

def unit(v):
    return np.asarray(v)/np.linalg.norm(v)

def proj(v):
    return np.outer(v,np.conj(v))

def gram(v):
    r = v @ v.conj().T
    return r / np.trace(r).real

def bloch(x,y,z):
    return (I2 + x*X + y*Y + z*Z)/2

def two(p,a,b,u,v):
    return p*proj(np.kron(a,u))+(1-p)*proj(np.kron(b,v))

def reduce(r,m=2):
    n = r.shape[0]//m
    t = r.reshape(m,n,m,n)
    return t.trace(axis1=1,axis2=3), t.trace(axis1=0,axis2=2)

def tables(r,m=2,bases=None):
    n = r.shape[0]//m
    if bases is None:
        U = basis(m,n)
        return r.diagonal().real.reshape(m,n), (U.conj().T @ r @ U).diagonal().real.reshape(m,n)
    return tuple((U.conj().T @ r @ U).diagonal().real.reshape(m,n)
                 for U in (np.kron(a,b) for a,b in bases))

def H(p):
    """Ignore only tiny negative roundoff. No positive mass is clipped."""
    if np.min(p)<-5.e-13:
        raise ValueError("negative eigenvalue or probability")
    p = np.maximum(p,0.)
    return float(-xlogy(p,p).sum())

def S(r):
    return H(np.linalg.eigvalsh(r))

def MI(p):
    return H(p.sum(0))+H(p.sum(1))-H(p)

def info(r,m=2,bases=None):
    if not np.allclose(r,r.conj().T,atol=1.e-12,rtol=0.) or abs(r.trace()-1)>1.e-12:
        raise ValueError("check Hermiticity and trace")
    a,b = reduce(r,m)
    quant = S(a)+S(b)-S(r)
    q,f = [MI(p) for p in tables(r,m,bases)]
    return dict(quant=quant,q=q,r=f,gap=quant-q-f)

def pack(t):
    return np.concatenate([t.real.ravel(),t.imag.ravel()])

def unpack(x,dim):
    h = len(x)//2
    return (x[:h]+1j*x[h:]).reshape(dim,-1)

def save_matrix(r):
    return dict(re=r.real.tolist(),im=r.imag.tolist())

def load_matrix(d):
    return np.array(d['re'])+1j*np.array(d['im'])

def random_vec(rng,shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)
