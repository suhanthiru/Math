"""Controls for the one-sided spin alignment estimate."""
import numpy as np
from check_adaptive import frame,z,norm2,q
from check_joint import kronall
from check_mixed_wedge import unit,hmat

def sym(D,i,j):
    return (D+D.swapaxes(i,j))*.5
def operators(k):
    e=np.array([[0.,1.],[-1.,0.]])
    spin=kronall([np.pad(e,((0,1),(0,1)))]*k)
    mass=kronall([np.diag([1.,1.,np.sqrt(.5)])]*k)
    proj=kronall([np.diag([1.,1.,0.])]*k)
    return e,spin,mass,proj
def coeffs(A,G,k,r):
    # A,G in selected-site, spectator, Q order.
    K=3**k;R=3**r
    D=(np.multiply.outer(A[:,:,0],G[:,:,1])-np.multiply.outer(A[:,:,1],G[:,:,0]))
    D=D.reshape(((3,)*k+(R,))*2)
    for i in range(k):D=sym(D,i,k+1+i)
    D=D.reshape(K,R,K,R).transpose(0,2,1,3).reshape(-1,R,R)
    H=np.multiply.outer(A[:,:,0],A[:,:,1])-np.multiply.outer(A[:,:,1],A[:,:,0])
    H=H.reshape(((3,)*k+(R,))*2)
    for i in range(k):H=sym(H,i,k+1+i)
    a=A.transpose(1,0,2).reshape(R,-1)
    g=G.transpose(1,0,2).reshape(R,-1)
    Z=np.einsum('si,tj->stij',a,g)
    Z=Z-Z.swapaxes(-1,-2)
    Z=Z.reshape((R,R)+((3,)*k+(2,))*2)
    L=[]
    for j in range(k):
        T=Z
        for i in range(k):
            if i!=j:T=sym(T,2+i,3+k+i)
        L.append(norm2(T))
    return D,norm2(H)/2,np.array(L),norm2(Z)/2
def avg_q(X,r):
    s=X.reshape((-1,)+(3,)*(2*r))
    q0=0.
    for mask in range(1<<r):
        Y=s
        m=r
        for i in reversed(range(r)):
            if mask>>i&1:
                Y=Y.trace(axis1=i+1,axis2=i+1+m)
                m-=1
        q0+=(-.5)**mask.bit_count()*norm2(Y)
    return q0
def run():
    assert __debug__
    count=0;err=0.;closest=1.
    def ge(x,y):
        nonlocal err
        err=max(err,float(np.max(np.asarray(y)-x)))
    def eq(x,y):
        ge(x,y);ge(y,x)
    for h in range(64):
        M=unit(z(3,2));N=unit(z(3,2))
        if h%2==0:
            M=unit(M@np.diag([1.,10.**(-h//8)]))
        if h%3==0:N=unit(M+10.**(-h//8)*N)
        P=np.outer(M[:,0],N[:,1])-np.outer(M[:,1],N[:,0])
        L=norm2(np.multiply.outer(M,N)-np.multiply.outer(N,M))
        ge(4*norm2(M)**2*norm2((P+P.T)/2),norm2(np.cross(*M.T))*L)
    print('local pointwise checks',64,'error',err)
    for k,r in [(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)]:
        e,U,W,T=operators(k)
        K=3**k;R=3**r
        dims=(3,)*(k+r)
        for stage in range(8):
            A=unit(z(K,R,2));G=unit((T@z(K,2*R)).reshape(K,R,2))
            if stage in (1,2,3,4):
                f=unit(T@z(K,2))
                u=unit(z(R));v=unit(z(R))
                d=(0.,1.e-6,3.e-3,.11)[stage-1]
                A=unit(f[:,None,:]*u[:,None]+d*A)
                G=unit(f[:,None,:]*v[:,None]+d*G)
            if stage==5:
                A=unit(A@np.diag([1.,1.e-7]))
            if stage==6:
                A=unit((T@A.reshape(K,-1)).reshape(K,R,2))
            if stage==7:A*=.791;G*=1.132
            B=((U@G.conj().reshape(K,-1)).reshape(K,R,2))@e.T
            eq(norm2(G),norm2(B))
            a=norm2(A);b=norm2(B)
            af=A.reshape(-1,2);bf=B.reshape(-1,2)
            w=np.array([norm2(hmat(af,dims,i)) for i in range(k+r)])
            D,tail,L,eta=coeffs(A,G,k,r)
            coef=norm2(D);gamma=min(w[:k])
            eq(tail,w[k:].sum())
            q0=q(af@bf.conj().T,dims,.5)
            aw=(W@A.reshape(K,-1)).reshape(-1,2)
            q1=q(aw@bf.conj().T,dims,.5)
            eq(avg_q(D,r),q1);ge(q0,q1);ge(q1,0.)
            c=(k+1)/2*(5/12)**(k-1)
            ge(2*6**k*a**2*coef,w[:k]*L)
            ge(L.sum(),2*c*eta)
            upper=5**k*(2**(r+1)*max(0.,q0)+6*(b/a)*tail) if r else max(0.,q0)
            ge(upper,coef)
            ge(k*6**k/c*a**2*max(0.,coef),gamma*eta)
            x=A.transpose(1,0,2).reshape(R,-1)
            y=G.transpose(1,0,2).reshape(R,-1)
            eq(eta,a*b-norm2(x@y.conj().T))
            f=np.linalg.svd(y,full_matrices=False)[2][0]
            if eta<a*b/2:
                ge(2*eta/b,norm2(x-np.outer(x@f.conj(),f)))
                ge(eta/a,norm2(y-np.outer(y@f.conj(),f)))
            count+=1
        print('selected',k,'remaining',r,'count',count,'error',err)
    assert err<2.e-10
if __name__=='__main__':run()
