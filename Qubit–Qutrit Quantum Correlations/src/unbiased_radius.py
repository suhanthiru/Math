"""Finite test about a Z-classical reference. All values are in nats.
Double-precision spectral computations here do not certify a sign.
"""
import numpy as np
from cqc import fourier,basis,info,proj

def logmean(p,q):
    p,q=np.broadcast_arrays(p,q)
    ans=np.zeros_like(p,dtype=float)
    ok=(p>0)&(q>0)
    m=np.maximum(p[ok],q[ok]); w=np.minimum(p[ok],q[ok])
    h=(m-w)/m
    tmp=m.copy()
    far=h>=1.e-4
    tmp[far]=(m[far]-w[far])/(np.log(m[far])-np.log(w[far]))
    close=(~far)&(h>0)
    tmp[close]*=-h[close]/np.log1p(-h[close])
    ans[ok]=tmp
    return ans

def transverse(P,T,R=None,details=False):
    """Optimal coefficient of the marginal and classical quadratic losses.
    Omits zero R outcomes. Matrices are restricted to positive support in L.
    """
    n=len(P)
    if R is None:R=fourier(n)
    b=(R.conj().T@(P+T)@R).diagonal().real
    p=P.trace().real;q=T.trace().real
    if min(p,q)<=0:return 0.
    v=logmean(p,q).item()
    l,U=np.linalg.eigh(P); r,V=np.linalg.eigh(T)
    LM=logmean(l[:,None],r)
    cols=[np.eye(n)/np.sqrt(v),np.eye(n)*(1j/np.sqrt(v))]
    for e,c in zip(R.T,b):
        if c>0:cols.append(np.sqrt(2/c)*(proj(e)-c*np.eye(n)))
    A=U.conj().T@np.array(cols)@V
    K=(A.conj()*LM).reshape(len(A),-1)@A.reshape(len(A),-1).T
    t,E=np.linalg.eigh(K.real)
    if details:
        C=U@(LM*np.tensordot(E[:,-1],A,axes=1))@V.conj().T
        return t,C
    return float(t[-1])

def test_state(rho):
    n=len(rho)//2
    P=rho[:n,:n];T=rho[n:,n:];C=rho[:n,n:]
    R=fourier(n)
    b=(R.conj().T@(P+T)@R).diagonal().real
    p=P.trace().real;q=T.trace().real
    if min(p,q)<=0:raise ValueError("pure Z marginal")
    Y=(R.conj().T@C@R).diagonal().real
    logits=2*np.divide(Y,b,out=np.zeros_like(b),where=b>0)
    delta=max(abs(C.trace())**2/(p*q),np.max(logits**2))
    k=transverse(P,T,R)
    return dict(k=float(k),delta=float(delta),slack=float(1.-delta-k),**info(rho))

def radius_example(e=.001):
    """Z-conditioned states commute with a nonconstant likelihood and not Q itself."""
    A=np.array([[1,0,0],[0,.75,.25],[0,.25,.75]])*.4
    D=np.diag([.5,-.25,-.25])
    R=fourier(3)
    C=e*(np.eye(3)+proj(R[:,0]))
    return np.block([[(A+A@D)/2,C],[C.conj().T,(A-A@D)/2]])

if __name__=="__main__":
    for e in (0.,.0001,.001,.003,.01,.02):
        a=radius_example(e)
        print(e,np.linalg.eigvalsh(a)[0],test_state(a))
