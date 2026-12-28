"""Independent binary64 checks for tn-plane.md, via partial traces."""
from itertools import product
from math import prod,sqrt
import numpy as np
from numpy.linalg import norm,svd,eigh,det
def tr(C,dims,R):
    n=len(dims)
    X=C.reshape(dims+dims)
    for j in reversed(range(len(dims))):
        if R>>j&1:
            X=np.trace(X,axis1=j,axis2=n+j)
            n-=1
    m=prod(X.shape[:n])
    return X.reshape(m,m)
def coeff(C,D,dims):
    h=np.zeros(4,complex)
    for i in range(8):
        h[i.bit_count()]+=np.vdot(tr(C,dims,i),tr(D,dims,i))
    return h
def q(h,t):return sum(v*(-t)**j for j,v in enumerate(h))/(1-t)**3
def projector(u):return np.outer(u,u.conj())
def pure(u,v,dims):
    x=projector(u);y=projector(v)
    a=[tr(x,dims,i) for i in range(8)]
    b=[tr(y,dims,i) for i in range(8)]
    r=[np.vdot(p,l).real for p,l in zip(a,b)]
    h=r[0]
    c=[sum((-1)**(i^j).bit_count()*r[j] for j in range(8) if i&j==j) for i in range(8)]
    def L(A):return sum(1.-norm(A[7^j])**2 for j in [1,2,4])
    l,m=L(a),L(b);g=sqrt(max(l,0)*max(m,0))
    assert sum(abs(t) for t in c)<=1+2*g+2.e-11
    w=coeff(x,y,dims)
    e=0.
    for t in [0.,.025,.23,.443,.5]:
        nu=t/(1-t)
        z=q(w,t)
        e=max(e,abs(z-sum((-nu)**i.bit_count()*c[i] for i in range(8))))
        assert abs(z-h)<=nu*(1-h)+(nu+nu**2)*g+2.e-11
    return e
def trial(A,U,dims,t):
    C=U@A@U.conj().T
    h=coeff(C,C,dims)
    a,b=svd(C,compute_uv=False)[:2]
    assert norm(C)**2-2*t/(1-t)*a*b<=q(h,t).real+2.e-11
    H=(A+A.conj().T)/2;K=(A-A.conj().T)/(2j)
    B=np.array([[det(H),0],[0,det(K)]]).real
    B[0,1]=B[1,0]=(det(H+K).real-B.trace())/2
    l,O=eigh(B);i=np.argmax(abs(l));j=1-i
    H,K=O[0,i]*H+O[1,i]*K,O[0,j]*H+O[1,j]*K
    assert abs(abs(l[i]-l[j])-a*b)<1.e-11
    # Either orientation of the eigenframe gives the same q.
    def evalq(X):
        V=U@X@U.conj().T
        return q(coeff(V,V,dims),t)
    flag=int(l[i]*l[j]>0)
    if flag:
        f=sqrt(l[j]/l[i]);G=f*H+1j*K
        assert abs(det(G))<1.e-11
        y=(1-f*f)*evalq(H)+evalq(G)
    else:y=evalq(H)+evalq(K)
    return flag,abs(y-q(h,t))
def main():
    rng=np.random.default_rng(648)
    def z(*a):
        x=rng.normal(size=a)+1j*rng.normal(size=a)
        return x/norm(x)
    n=0;p=0;counts=[0,0];err=0.
    for dims in [(2,2,2),(3,3,3),(2,3,5),(3,4,5)]:
        D=prod(dims)
        for i in range(40):
            u,v=z(D),z(D)
            if i%4==0:v=u
            if i%4==1:v+=2*u;v/=norm(v)
            if i%4==2:v-=u*np.vdot(u,v);v/=norm(v)
            if i%4==3:u=np.kron(np.kron(z(dims[0]),z(dims[1])),z(dims[2]))
            err=max(err,pure(u,v,dims));n+=1
            U=np.linalg.qr(z(D,2))[0]
            for t in [.17,.42,.5]:
                f,e=trial(z(2,2),U,dims,t);counts[f]+=1;err=max(err,e)
                a,b=rng.random(2)
                X=np.zeros((dims[0],)*2);X[0,0]=a;X[1,1]=b
                C=np.kron(X,np.kron(projector(z(dims[1])),projector(z(dims[2]))))
                e=abs(q(coeff(C,C,dims),t)-(a*a+b*b-2*t/(1-t)*a*b))
                err=max(err,e);p+=1
    assert err<2.e-11 and min(counts)>0
    print('pure pairs',n,'complex tests by determinant sign',counts,'sharp examples',p)
    print('largest identity error',err,'tolerance',2.e-11)
if __name__=='__main__':
    assert __debug__
    main()
