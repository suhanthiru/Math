"""Direct numerical sanity checks, independent of all verifier routines."""
from itertools import permutations,product
from functools import reduce
from math import prod
import numpy as np
from numpy.linalg import norm

def reduce_state(C,W):
    T=C.reshape((3,)*8)
    d=4
    for j in reversed(range(4)):
        if j in W:T=np.trace(T,axis1=j,axis2=d+j);d-=1
    return T.reshape(3**d,3**d)

def sums(C):
    a=np.zeros(5)
    for word in product([0,1],repeat=4):
        a[sum(word)]+=norm(reduce_state(C,[i for i,h in enumerate(word) if h]))**2
    return a

def geom(U):
    A=U.reshape(3,3,3,3,2)
    # Contract the alternating projector on the first site directly.
    perm=list(permutations(range(3)))
    alt=np.zeros((3,3,3))
    for p in perm:alt[p]=(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])/np.sqrt(6)
    def permute(B,j):
        vals=[]
        for p in perm:
            ix=list(range(12))
            for i,k in enumerate(p):ix[j+4*i]=j+4*k
            vals.append(B.transpose(ix))
        return sum(vals)/6
    result=0.
    for i in range(4):
        a=np.moveaxis(A,i,0)
        E=np.einsum('ijk,iabcd,jefgh,klmno->abcdefghlmno',alt,a,a,a,optimize=True)
        for j in range(3):
            Z=E
            for k in range(3):
                if k!=j:Z=permute(Z,k)
            Z=np.moveaxis(Z,(j,j+4,j+8),(0,1,2))
            Y=alt.reshape(27)@Z.reshape(27,-1)
            result+=norm(Z)**2-norm(Y)**2
    return result/12

def q(t,S):return sum((-t)**j*v for j,v in enumerate(S))

def main():
    rng=np.random.default_rng(501)
    def vec(*s):
        X=rng.normal(size=s)+1j*rng.normal(size=s)
        return X/norm(X)
    def iso(n,k):return np.linalg.qr(vec(n,k))[0]
    def kprod(L):return reduce(np.kron,L)
    def P(a):return np.outer(a,a.conj())
    def check(C,z):
        S=sums(C)
        a,b=np.linalg.svd(C,compute_uv=False)[:2]
        p=a*a+b*b
        for t in (.1,.399,.495,.5):
            g=(1-t)**3*(p-t*(a+b)**2)+8*t**4*a*b*b*z/(a+b)
            assert q(t,S)>=g-1.e-10
        return 16*q(.5,S)
    err=0.;n=m=0
    for _ in range(10):
        U=iso(81,2)
        A=vec(2,2)
        z=geom(U/np.sqrt(2))
        assert z>0
        for j in range(10):
            A=vec(2,2)
            check(U@A@U.conj().T,z)
            n+=1
        a,b=sorted(rng.random(2),reverse=True)
        X=U*np.sqrt(np.array([a,b])/(a+b))
        e=geom(X)
        assert (a+b)**2*e>=8*a*b*b*z/(a+b)-1.e-11
        for sign in (-1,1):
            C=a*P(U[:,0])+sign*b*P(U[:,1])
            h=check(C,z)
            assert h>=(a-b)**2+(a+b)**2*e-1.e-10
    J=np.array([[0,1],[-1,0]])
    for r in range(1,5):
        B=kprod([iso(3,2) for _ in range(r)])
        T=kprod([J]*r)
        for j in range(6):
            u=vec(2**r)
            if not r%2:
                # Solve u^T T u = 0 by changing one coordinate.
                i=np.argmax(abs(T@u))
                u[i]-=(u@T@u)/(2*(T@u)[i])
                u/=norm(u)
            v=T@u.conj()
            assert abs(np.vdot(u,v))<1.e-11
            w=vec(3**(4-r))
            U=np.kron(B@np.stack([u,v],axis=1),w[:,None])
            z=geom(U/np.sqrt(2)) if not j else 0.
            err=max(err,abs(z))
            C=P(U[:,0])-(-1)**r*P(U[:,1])
            err=max(err,abs(check(C,z)))
            m+=1
    print('seed',501,'complex',n,'Hermitian',20,'spin examples',m,'largest zero error',err)
    assert err<1.e-10
if __name__=='__main__':main()
