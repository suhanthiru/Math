"""Diagnostics for two rejected sufficient conditions. Both reference
states here are limits of faithful states on the qubit and qutrit.
The calculation already restricts Bob to the invariant plane.
"""
from cqc import *
from outer_root import norm4

def UV(x,z,p,u):
    r=unit([1.,np.sqrt(2.)]);b=unit([np.sqrt(p),np.sqrt(1.-p)])
    R=proj(r);Q=np.diag([1.,0.])
    alpha=bloch(x,0.,z).real
    rho=proj(b)
    def likelihood(O,j,E):
        h=np.vdot(rho,E)
        D=(u-j)/(1-j*j)*(E-h*I2)/(1.-h)
        return np.kron(O-j*I2,D)
    A=likelihood(Z,z,Q)
    B=likelihood(X,x,I2-R)
    H=np.zeros((4,4))
    for C in A,B:
        e,V=np.linalg.eigh(C)
        H+=(V*np.log1p(e))@V.T
    d,W=np.linalg.eigh(H)
    a,V=np.linalg.eigh(alpha)
    U=np.kron((V*np.sqrt(a))@V.T,I2)
    V=np.kron(I2,rho)
    w=norm4(W.T@U@W,W.T@V@W,d/4)[0]
    # Actual trace at the limit is the two-dimensional exponential
    # of the compression to b.
    J=np.kron(I2,b[:,None])
    y,L=np.linalg.eigh(alpha)
    H1=(L*np.log(y))@L.T+J.T@H@J
    exact=np.exp(np.linalg.eigvalsh(H1)).sum()
    return w-1,exact-1
def direct(t):
    A=np.kron(X+np.diag([0,2]),X-np.diag([0,2*np.sqrt(2)]))
    R=np.kron(Z,Z)
    B=R@A@R
    e,V=np.linalg.eigh(A)
    L=(V*np.log1p(t*e))@V.T
    H=(L+R@L@R)/2
    w,U=np.linalg.eigh(H)
    q=(U[0]**2)@np.exp(w)
    return q-1,(q-1)/t**5
if __name__=='__main__':
    for p in [1/8,1/9,.14,.15]:
        for u in [.95,.99,.999,.99999,1.-1.e-9]:
            print(p,u,UV(.6,.7,p,u))
    for k in [10,16,32,64,128]:
        print(k,direct(1/k))
