"""Physical checks for the determinant with a common opposite map."""
from fractions import Fraction as F
import numpy as np
from check_adaptive import frame,z,norm2
from check_mixed_wedge import mix,hmat,unit,pd
def arithmetic():
    c=F(51,100)
    assert F(1,2)**2-c*(1-c)==F(1,10000)
    assert F(2,17)*(F(1,2)-F(4999,10000))>F(1,100000)
    w=F(5,24)*c*(1-c)
    H=3*5292*c/w
    assert H==155520 and c*H<282**2
    assert 10584*283**2+2*H<850000000
    print('area bound',w,'loss bound',H,'coefficient',10584*283**2+2*H)
def score(A,B):
    return sum(pd(X,B,(3,)*3) for X in A)
def w0(A):
    X=np.zeros((3,27,2),complex);X[:len(A)]=A
    return norm2(hmat(X.reshape(-1,2),(3,)*4,0))
def delete(U,j,u):
    H=U.reshape((3,)*3+(2,))
    Y=np.moveaxis(H,j,0).reshape(3,-1)
    Z=Y-np.outer(u,u.conj()@Y)
    return np.moveaxis(Z.reshape(3,3,3,2),0,j).reshape(-1,2)

def controls():
    assert __debug__
    arithmetic()
    worst=0.;count=0;neg=0.
    def eq(a,b):
        nonlocal worst
        worst=max(worst,abs(a-b))
    def ge(a,b):
        nonlocal worst
        worst=max(worst,b-a)
    a,b=1.,1.
    J=np.array([[0,1],[-1,0.]])
    for r in [2,3]:
        for l in range(21):
            A=(frame(r*27)/np.sqrt(2)).reshape(r,27,2)
            B=unit(z(27,2))
            if l%3==0:
                B=frame(27)/np.sqrt(2)
            if l%3==1:
                B=unit(B@np.diag([1.,0.]))
            if l%3==2:
                B=np.kron(np.eye(3)[:,:2],frame(9,1))/np.sqrt(2)
                C=np.array([np.kron(np.eye(3)[:,:2],frame(9,1)) for _ in range(r)])
                A=np.linalg.qr((C+10.**(-min(7,l//3+1))*A).reshape(-1,2))[0].reshape(r,27,2)/np.sqrt(2.)
            e=score(A,B);s=np.linalg.svd(B,compute_uv=False)
            ge(e,2/17*(.5-s.prod()))
            Q=[hmat(B,(3,)*3,j) for j in range(3)]
            w=[norm2(q) for q in Q]
            j=np.argmax(w)
            ge(w[j],(5/24)*s.prod()**2)
            if w[j]>1.e-14:
                H=Q[j]
                val,U=np.linalg.eigh(H.conj().T@H);u=U[:,-1]
                P=np.array([delete(X,j,u) for X in A])
                d=norm2(A-P)
                f=sum(mix(B,X,(3,)*3,j)[0] for X in A)
                ge(5292*s[0]**2*e,f);ge(f,val[-1]*d)
                ep=score(P,B)
                ge((np.sqrt(max(e,0.))+s[0]*np.sqrt(d))**2,ep)
                ge(2*d,w0(A)-w0(P))
                ge((r-1)*10584*ep,w0(P))
                if s[0]**2<=.51:
                    ge(155520*e,d)
            ge((r-1)*850000000*e,w0(A))
            R=z(2,2);C=A@R;Y=unit(z(27,2))
            eq(w0(C),w0(A)*abs(np.linalg.det(R))**2)
            eq(score(C,Y),score(A,Y@R.conj().T))
            ge((r-1)*1700000000*np.linalg.norm(C.reshape(-1,2),2)**2*score(C,Y),w0(C))
            V=(frame(3)*np.array([1.,1.])).astype(complex)
            if r==2:
                t=unit(np.cross(V[:,0],V[:,1]).conj())
                X=V@A.reshape(2,-1)
                Z=np.kron(t[:,None],Y)
                eq(pd(X.reshape(81,2),Z,(3,)*4),score(A,Y))
            E=np.kron(unit(z(3,1)),B)
            D=np.zeros((3,27,2),complex);D[:r]=A
            C=D.reshape(81,2)
            ge(pd(C,E,(3,)*4),.5*e)
            count+=1
        print('rows',r,'cases',count,'error',worst)
    assert worst<1.e-10
if __name__=='__main__':controls()
