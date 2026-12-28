"""Test the one-active exclusion including the negative-minimum implication."""
from fractions import Fraction as F
from math import sqrt
import numpy as np
from check_adaptive import z,frame,norm2
from check_row_gap import mapply
from check_single_swap import distribution

def constants():
    s=F(14143,10000)
    assert s*s>2
    r=F(19,1000);u=F(69,1000);v=F(1,8)
    k=2*s*r # upper bound on r/sqrt(v)
    assert 1-8*r-8*r*r>0
    assert k*(1+4*r)/(1-8*r-8*r*r)<u
    assert s*(r+u)<v
    assert s*u<F(35,100) and F(35,100)**2<v
    assert s*F(35,100)>F(49,100)
    h=F(4,18000)*F(8,5)
    e=h/(1-2*h)
    assert e<F(1,2800) and F(1,2798)<r*r
    assert e/(1-2*e)<r*r
    # Generic lower-copy argument, nu <= 1/2.
    d=1-s/4-F(1,64)
    assert d>0 and (1+s/8)/(4*d)<F(47,100)
    assert s*(s/8+F(47,100))<1
    print('r, u',r,u,'margin',v-s*(r+u),'threshold bound',e/(1-2*e))

def flat(A):return A.reshape(-1,2)
def fc(A,B):return flat(A)@flat(B).conj().T
def scalar(X,Y,n):return np.vdot(X,mapply(Y,(3,)*n))
def q(X,n):return scalar(X,X,n).real
def mag(a):return sqrt(max(float(norm2(a)),0.))
def unit(a):return a/mag(a)
def bell(s):
    A=np.zeros((3,len(s),2),complex)
    A[0,:,0]=A[1,:,1]=s/sqrt(2.)
    return A
def tr0(T):
    s=(T[0,:,0]+T[1,:,1])/sqrt(2.)
    return s,T-bell(s)
def cross(x,y):return np.outer(x,y.conj())
def energy(U,t,m,left):
    return sum(q(cross(x,t) if left else cross(t,x),m) for a in U for x in a.T)
def check():
    assert __debug__
    constants()
    worst=0.;cnt=0
    def eq(a,b):
        nonlocal worst
        worst=max(worst,abs(a-b))
    def ge(a,b):
        nonlocal worst
        worst=max(worst,b-a)
    for n in (2,3,4):
        m=n-1;dim=3**m;nu=1/2**m
        for i in range(14):
            s=unit(z(dim));t=unit(z(dim))
            U=tr0(z(3,dim,2))[1]
            U[2]-=s[:,None]*(s.conj()@U[2])
            D=tr0(z(3,dim,2))[1]
            U=unit(U)*(.0189 if i<8 else .17)
            D=unit(D)*(.0688 if i<8 else .21)
            A0,B0=bell(s),bell(t)
            A=A0+U;B=B0+D
            a,b=mag(U),mag(D)
            S,L,R,T=fc(A0,B0),fc(A0,D),fc(U,B0),fc(U,D)
            V=sqrt(max(0.,energy(U,t,m,True)));W=sqrt(max(0.,energy(D,s,m,False)))
            eq(q(S,n),0.);eq(q(L,n),.5*W*W);eq(q(R,n),.5*V*V)
            eq(scalar(S,L,n),0.);eq(scalar(S,R,n),0.)
            ge(.5*V*W,abs(scalar(S,T,n))+abs(scalar(L,R,n)))
            ge(V*a*b/sqrt(2),abs(scalar(R,T,n)))
            ge(W*a*b/sqrt(2),abs(scalar(L,T,n)))
            ge(q(fc(A,D),n),.5*(W*W-2*sqrt(2)*W*a*b-a*a*b*b))
            ge(.5*V*W+V*a*b/sqrt(2),abs(scalar(fc(A,B0),fc(A,D),n)))
            X,Y=U[2],D[2]
            x,y=mag(X),mag(Y)
            f=sqrt(energy(U[2:],t,m,True))/x
            g=sqrt(energy(D[2:],s,m,False))/y
            c=scalar(fc(X,Y),cross(s,t),m)
            w=sqrt(max(0.,(f*f-nu)*(g*g-nu)))
            ge(w*x*y,abs(c));ge(f*g-nu,w)
            V1=sum(q(fc(X,v),m) for v in B[:2])
            V2=sum(q(fc(u,Y),m) for u in A[:2])
            T0=sum(fc(u,v) for u,v in zip(A[:2],B[:2]))
            ge(V1,.5*x*x*max(0.,f-sqrt(2)*b)**2)
            ge(V2,.5*y*y*max(0.,g-sqrt(2)*a)**2)
            ge(a*b*x*y,abs(scalar(fc(X,Y),T0,m)-c))
            K=fc(A[:2],B[:2])
            K=np.pad(K,[(0,dim)]*2)
            h=V1+V2-scalar(fc(X,Y),T0,m).real
            eq(q(fc(A,B),n),q(K,n)+h+.5*q(fc(X,Y),m))
            if i<8:ge(h,0.)
            # A minimizing opposite factor is an ordinary eigenvector.
            # Use a smaller version for the first two sizes, complete at n=4 twice.
            if n<=3 or i<2:
                cols=[]
                for E in np.eye(A.size):
                    E=E.reshape(A.shape)
                    cols.append((mapply(fc(A,E),(3,)*n).conj().T@flat(A)).ravel())
                H=np.column_stack(cols)
                eg,Z=np.linalg.eigh(H)
                C=Z[:,0].reshape(A.shape)
                eq(q(fc(A,C),n),eg[0])
                Q,P=tr0(C)
                eq(scalar(fc(A,P),fc(A,C),n),eg[0]*norm2(P))
            F0=np.linalg.qr(flat(A))[0]
            p,bits=distribution(F0,(3,)*n)
            off=p[(bits.sum(1)==1)&(bits[:,0]==0)].sum()
            H=F0.reshape(3,dim,2).transpose(1,0,2).reshape(dim,-1)/sqrt(2.)
            e=1-np.linalg.svd(H,compute_uv=False)[0]**2
            f=p[bits[:,0]==0].sum()
            ge(f,e*(1-e));ge(f,.5*e)
            if m>=2:ge(off,(m/2)*(5/12)**(m-2)*f)
            cnt+=1
        print('n',n,'cases',cnt,'maximum discrepancy',worst,flush=True)
    assert worst<2.e-12
if __name__=='__main__':check()
