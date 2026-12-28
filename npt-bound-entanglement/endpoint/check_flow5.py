"""Control examples for the polynomial flow argument.
Direct complex entries check the ordered Euler maps, gauge and radial correction.
The polynomial observability lemma in flow-gap.md is analytic.
"""
import numpy as np
from math import sqrt
import check_adaptive as prior
import check_conditional as cond
rng=np.random.default_rng(184043)
def z(*n):return rng.normal(size=n)+1j*rng.normal(size=n)
def n2(x):return np.vdot(x,x).real
def tp(v,n):
    a=np.array([1.])
    for j in range(n):a=np.kron(a,v)
    return a
def test():
    assert __debug__
    worst=[0.,0.,0.,0.,0.,0.,0.]
    def compare(i,A,B):
        d=np.max(np.abs(A-B))/(1+np.linalg.norm(A)+np.linalg.norm(B))
        assert d<1.e-11
        worst[i]=max(worst[i],float(d))
    count=0
    for N in (1,2):
        d=3**N*2
        I=np.arange(d*d).reshape(((3,)*N+(2,))*2)
        def swapop(k):
            return np.eye(d*d)[I.swapaxes(k,k+N+1).ravel()]
        W=swapop(N)
        for j in range(N):W=W-.5*W@swapop(j)
        s=sqrt(d)
        for it in range(6):
            A=np.linalg.qr(z(d//2,2))[0]/sqrt(2.)
            B=z(d//2,2);B/=sqrt(n2(B))
            a=A.ravel();b=B.ravel()
            w=np.kron(a,b)
            u=W@w
            gA=u.reshape(d,d)@b.conj()
            gB=u.reshape(d,d).T@a.conj()
            f=np.vdot(w,u).real
            compare(0,f,prior.q(A@B.conj().T,(3,)*N,.5))
            va=np.zeros_like(a);vb=np.zeros_like(b);target=0.
            for r in (4,5):
                v=tp(a,r-2)
                # H=|l><h|, both factors arbitrary.
                for kind in 'ab':
                    h=z(len(v),d);l=z(len(v),d)
                    U=np.kron(v,w).reshape(-1,d,d)
                    V=np.kron(v,u).reshape(-1,d,d)
                    c=b if kind=='a' else a
                    if kind=='a':U=U.swapaxes(1,2);V=V.swapaxes(1,2)
                    # Trace on the last slot of X W without explicitly storing X.
                    q=l.ravel().conj()@U.reshape(-1,d)
                    p=h.ravel().conj()@V.reshape(-1,d)
                    paired=np.vdot(p,q).real/s
                    LHL=(v.conj()@h)*np.vdot(l,np.outer(v,c))
                    change=LHL/(2*s)
                    grad=gB if kind=='a' else gA
                    compare(1,paired,2*np.vdot(grad,change).real)
                    coeff=(1 if r==5 else 1/s)*(-1 if kind=='a' and r==5 else 1)
                    if kind=='a':vb-=coeff*change
                    else:va-=coeff*change
                    target-=coeff*paired
                    count+=1
            X=va.reshape(A.shape);Y=vb.reshape(B.shape)
            D=A.conj().T@X+X.conj().T@A
            JA=X-A@D;JB=Y+B@D
            compare(2,JA.conj().T@A+A.conj().T@JA,np.zeros((2,2)))
            compare(3,X@B.conj().T+A@Y.conj().T,JA@B.conj().T+A@JB.conj().T)
            lam=np.vdot(B,JB).real
            JB-=lam*B
            compare(4,np.vdot(B,JB).real,0.)
            df=2*(np.vdot(gA,JA)+np.vdot(gB,JB)).real
            compare(5,df,target-2*lam*f)
    for N in (2,3):
        U=np.linalg.qr(z(3**N,2))[0]
        t,R,_=cond.tests(U,N)
        pad=U
        for i in range(4-N):pad=np.kron(pad,np.array([[1.],[0.],[0.]]))
        _,V,_=cond.tests(pad,4)
        assert V>=R-1.e-12
        compare(6,R,V)
    print('ordered Euler pairings',count,'normalization checks',count//4,'padding tests',2)
    print('relative defects',worst)
    print('passed')
if __name__=='__main__':test()
