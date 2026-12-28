"""Reproduce the marginal bound, its extremizers and the Werner application.

Python 3 and NumPy. Rational weights are checked with fractions.
Complex controls are separate from the analytic proof.
"""
from fractions import Fraction as F
from itertools import product
import numpy as np
from numpy.linalg import norm,eigvalsh,qr,svd

rng=np.random.default_rng(280455)
def circle(d):
    h=sum(d)/2
    assert max(d)<=h
    pts=[0]
    for x in d:pts.append(pts[-1]+x)
    a=list(zip(pts,pts[1:]))
    W=[[sum(max(0,min(v,l+t)-max(u,k+t)) for t in (h,-h))
        for k,l in a] for u,v in a]
    return W

def rational():
    count=0
    for r in range(2,6):
        for a in product(range(1,5),repeat=r):
            d=[F(x*x) for x in a]
            if 2*max(d)>sum(d):continue
            w=circle(d)
            assert all(sum(w[i])==d[i] and w[i][i]==0 for i in range(r))
            assert all(w[i][j]==w[j][i]>=0 for i in range(r) for j in range(r))
            assert 2*sum(w[i][j] for i in range(r) for j in range(i))==sum(d)
            count+=1
    print('rational circle weights',count)

def rand(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def unit(n):return qr(rand(n,n))[0]
def outer(v):return np.outer(v,v.conj())
def pt(R,n,m):
    return R.reshape(n,m,n,m).swapaxes(1,3).reshape(n*m,n*m)
def partial(R,n,m):
    return R.reshape(n,m,n,m).trace(axis1=1,axis2=3)
def sharp(d):
    s=sum(d[1:])
    return 2*np.sqrt(d[0]*s) if d[0]>=s else sum(d)
def optimizer(X,T):
    n,m=X.shape
    U,s,Vh=svd(T@X,full_matrices=True)
    r=sum(s>1.e-11)
    d=s[:r]**2
    P=np.zeros((n*m,n*m))
    if r<=1:
        P[1,1]=1
        r=1
    else:
        h=sum(d[1:])
        w=circle(d) if d[0]<=h else None
        for i in range(r):
            for j in range(i+1,r):
                if w is None:
                    if i:continue
                    l,b=d[j]/h,1.
                else:
                    l,b=w[i][j]/d[i],w[i][j]/d[j]
                v=np.zeros(n*m)
                v[i*m+j],v[j*m+i]=np.sqrt(l),-np.sqrt(b)
                P+=outer(v)
    for i in range(r,n):P[i*m,i*m]=1
    R=pt(P,n,m)
    A=np.kron(T@U,Vh.T)
    return A@R@A.conj().T,s*s
def tests():
    errors=[];minslack=100;balanced=0
    for n,m in [(2,2),(3,4),(4,3),(5,5),(6,4)]:
        for j in range(50):
            T=unit(n)
            d=np.ones(n) if j%4==0 else np.sort(rng.random(n))[::-1]
            if j%7==0:d[1:]=0
            if j%17==0:d[:]=0
            rho=(T*d)@T.conj().T
            root=(T*np.sqrt(d))@T.conj().T
            X=rand(n,m)
            if j%5==0:X=unit(n)@np.eye(n,m)@unit(m)
            X/=norm(X)
            R,q=optimizer(X,root)
            balanced+=int(2*q[0]<=sum(q))
            s=np.vdot(X.ravel(),R@X.ravel())
            errors+=[norm(partial(R,n,m)-rho),abs(s+sharp(q))]
            assert min(eigvalsh(pt(R,n,m)))>-1.e-11
            minslack=min(minslack,min(eigvalsh(R))+np.sqrt(d[0]*d[1]))
            # Exact eigenvalue extremizer for the same prescribed, possibly singular marginal.
            Y=np.zeros((n,m))
            Y[0,1]=1/np.sqrt(2);Y[1,0]=-1/np.sqrt(2)
            L,a=optimizer(T@Y,root)
            errors.append(abs(min(eigvalsh(L))+np.sqrt(d[0]*d[1])))
            t=rng.uniform(.12,1)
            U=unit(n)
            V=root@U@np.diag([t]+[1/t]*(n-1))@U.conj().T@root
            minslack=min(minslack,min(eigvalsh(R+np.kron(V,np.eye(m)))))
    print('complex fixed-marginal cases',250,'balanced branch',balanced,'max error',max(errors),'least slack',minslack)
    assert max(errors)<1.e-10 and minslack>-1.e-10

def phase():
    errs=[]
    for m in range(2,6):
        d=rng.random(m)
        t=rng.uniform(.2,1.)
        c=np.sqrt(np.array([t]+[1/t]*(m-1)))
        z=np.exp(2j*np.pi*np.array(list(product(range(3),repeat=m)))/3)
        Y=np.einsum('ki,kj->kij',np.sqrt(c*d)*z,z.conj()/np.sqrt(c)).reshape(len(z),-1)
        A=Y.T@Y.conj()/len(z)
        v=np.diag(np.sqrt(d)).ravel()
        J=outer(v)+np.kron(np.diag(d*c*c),np.eye(m))-A
        errs.append(norm(J-np.diag(J.diagonal())))
        assert min(J.diagonal().real)>-1.e-12
    print('cube-root decompositions',len(errs),'off-diagonal error',max(errs))
    assert max(errs)<1.e-12

def gram(C,k):
    Y=C.reshape(len(C),*([3]*(2*k)))
    for i in range(k):
        A=np.moveaxis(Y,(1+i,1+i+k),(-2,-1))
        Z=A-.5*A.trace(axis1=-2,axis2=-1)[...,None,None]*np.eye(3)
        Y=np.moveaxis(Z,(-2,-1),(1+i,1+i+k))
    return C.reshape(len(C),-1).conj()@Y.reshape(len(C),-1).T

def obstruction():
    X=np.zeros((9,9))
    X[0,0]=1
    X[4::4,4::4]=-.25
    T=np.zeros((9,9));T[0,4]=1
    C=np.kron(X,T)
    W=np.zeros((9,3))
    for k in range(3):
        i=(k+1)%3;j=(k+2)%3
        W[3*i+j,k]=1;W[3*j+i,k]=-1
    Q=gram(C.reshape(3,27,3,27).transpose(0,2,1,3).reshape(9,27,27),3)
    R=pt(Q,3,3)
    assert np.array_equal(partial(R,3,3),np.diag([.5,3/32,3/32]))
    assert np.array_equal(W.T@R@W/2,np.diag([3/32,-1/8,-1/8]))
    assert gram(C[None],4)[0,0]==3/16
    print('padded two-negative example, dyadic exact checks passed')
def werner():
    W=np.zeros((9,3))
    for k in range(3):
        i=(k+1)%3;j=(k+2)%3
        W[3*i+j,k]=1/np.sqrt(2);W[3*j+i,k]=-1/np.sqrt(2)
    errs=[];slack=100;seen=np.zeros(4,int)
    for t in range(72):
        A,B=[rand(81,2) for _ in range(2)]
        if t<24:
            A,B=[np.kron(np.eye(3,2),rand(27,1)) for _ in range(2)]
            if t:
                A+=10**(-1-t%5)*rand(81,2)
                B+=10**(-1-t%5)*rand(81,2)
        C=A@B.conj().T
        C/=norm(C)
        value=gram(C[None],4)[0,0].real
        for l in range(4):
            D=np.moveaxis(C.reshape([3]*8),(l,l+4),(0,1)).reshape(9,27,27)
            Q=gram(D,3)
            R=pt(Q,3,3)
            S=np.trace(R).real
            p=eigvalsh(partial(R,3,3))
            q=eigvalsh(R.reshape(3,3,3,3).trace(axis1=0,axis2=2))
            g=np.sqrt(max(0,min(p[2]*p[1],q[2]*q[1])))
            a=eigvalsh(W.T@R@W)
            seen[sum(a<-1.e-10)]+=1
            errs.append(abs(value-S/2-sum(a)))
            slack=min(slack,min(eigvalsh(R))+g,value-(S/2-g+a[1]+a[2]))
    print('four-copy slices',len(errs),'counts by negative index',seen,'max error',max(errs),'least slack',slack)
    assert max(errs)<1.e-11 and slack>-1.e-11 and seen[1]>0
if __name__=='__main__':
    assert __debug__
    obstruction()
    rational()
    phase()
    tests()
    werner()
