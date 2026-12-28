"""Deterministic complex consistency tests for adaptive-qubit.md. No optimizer."""
import numpy as np

rng=np.random.default_rng(20261228)
def z(*shape):
    return rng.normal(size=shape)+1j*rng.normal(size=shape)
def frame(d,k=2):
    return np.linalg.qr(z(d,k))[0]
def norm2(X):
    return float(np.vdot(X,X).real)
def vals(C):
    a,b=np.linalg.svd(C,compute_uv=False)[:2]
    return np.array((norm2(C),(a+b)**2,(a-b)**2))
def q(C,dims,t):
    # Partial traces directly, with the last site traced first.
    value=0.
    for mask in range(1<<len(dims)):
        X=C.reshape(dims+dims)
        k=len(dims)
        for j in reversed(range(len(dims))):
            if mask>>j & 1:
                X=X.trace(axis1=j,axis2=k+j)
                k-=1
        value+=(-t)**mask.bit_count()*norm2(X)
    return value

def test():
    assert __debug__
    worst=0.
    mins={}
    def same(x,y):
        nonlocal worst
        worst=max(worst,np.max(np.abs(x-y)))
    def ge(key,x,y):
        mins[key]=min(mins.get(key,np.inf),x-y)
    count=0
    for dims in [(2,2),(2,3,3),(2,3,3,2),(3,2,3),(4,3,2),(5,2,2,2)]:
        d,R=dims[0],dims[1:]
        m=int(np.prod(R))
        for j in range(36):
            count+=1
            L=frame(d,2)
            S=np.array([1.,[0.,1.,rng.random()][j%3]])
            S/=np.linalg.norm(S)
            V=frame(d*m)
            if j%4==2:
                V=np.kron(frame(d,2),np.eye(m))@frame(2*m)
            U=np.kron(L,np.eye(m))@frame(2*m)
            if j%4==3:U,V=V,U
            t=[.5,.0,rng.random()*.5][(j//3)%3]
            C=(U*S)@V.conj().T
            if j%4==3:C=C.conj().T
            p,l,delta=vals(C)
            X=C.reshape(d,m,d,m)
            tau=norm2(X.trace(axis1=0,axis2=2))
            D=sum(vals(X[i,:,k,:])[2] for i in range(d) for k in range(d))
            ge('ordinary delta',D,delta)
            ge('ordinary trace',D,p+tau-l)
            H=np.kron(np.linalg.qr(np.column_stack((L,z(d,d-2))))[0],np.eye(m))
            X=(H.conj().T@C@H).reshape(d,m,d,m)
            K=X[:2,:,:2,:].reshape(2*m,2*m)
            ex=[X[i,:,k,:] for i in range(2) for k in range(2,d)]
            qk=q(K,(2,)+R,t)
            same(q(C,dims,t),qk+sum(q(Y,R,t) for Y in ex))
            ge('one-sided split',vals(K)[2]+sum(vals(Y)[2] for Y in ex),delta)
            ge('TN',q(C,dims,t),(1-t)**(len(dims)-1)*(p-t*l))
            # Rebalance factors after compression.
            a,s,b=np.linalg.svd(K,full_matrices=False)
            A=(a[:,:2]*np.sqrt(s[:2])).reshape(2,m,2)
            B=(b[:2].conj().T*np.sqrt(s[:2])).reshape(2,m,2)
            rho=sum(np.einsum('imk,jmk->ij',T,T.conj()) for T in [A,B])
            Z=np.linalg.eigh(rho)[1]
            p0,l0,delta0=vals(K)
            tau0=norm2(K.reshape(2,m,2,m).trace(axis1=0,axis2=2))
            basis=[Z@np.array([[1,1],[c,-c]])/np.sqrt(2.) for c in [1,1j]]+[Z]
            P=np.zeros((4,4),complex)
            mass=dperp=qperp=0.
            for axis,W in enumerate(basis):
                a,b=0.,0.
                for u,v in [W.T,W.T[::-1]]:
                    w=np.kron(u,v.conj())
                    P+=np.outer(w,w.conj())/2
                    Au=u.conj()@A.reshape(2,-1)
                    Bv=v.conj()@B.reshape(2,-1)
                    if axis<2:same(norm2(Au),norm2(Bv))
                    Y=Au.reshape(m,2)@Bv.reshape(m,2).conj().T
                    mass+=norm2(Y)/2
                    a+=vals(Y)[2]
                    b+=q(Y,R,t)
                if axis<2:ge('per balanced axis',a,delta0/2)
                dperp+=a/2
                qperp+=b/2
            e=np.eye(2).ravel()
            same(P,np.eye(4)-np.outer(e,e)/2)
            same(mass,p0-.5*tau0)
            ge('adaptive',dperp,delta0/2)
            standard=[K.reshape(2,m,2,m)[i,:,h,:] for i in range(2) for h in range(2)]
            same(qk,(1-2*t)*sum(q(Y,R,t) for Y in standard)+2*t*qperp)
            dsum=(1-2*t)*sum(vals(Y)[2] for Y in standard)+2*t*dperp
            ge('transfer',(1-2*t)*(p0-t*tau0)+t*dsum,(1-t)*(p0-t*l0))
    for n in range(1,6):
        for r in (0.,.42,1.):
            C=np.zeros((2**n,2**n),complex)
            C[0,0]=1.
            C[-1,-1]=-(-1)**n*r
            same(q(C,(2,)*n,.5),2.**(-n)*(1-r)**2)
            C[-1,-1]=0
            C[len(C)//2,len(C)//2]=r
            for t in (.13,.4,.5):
                same(q(C,(2,)*n,t),(1-t)**(n-1)*(1+r*r-t*(1+r)**2))
    print(count,'complex inputs, 60 sharpness cases, worst identity error %.3g'%worst)
    for k,v in mins.items():print(k,'minimum slack %.5g'%v)
    assert worst<2e-12 and min(mins.values())>-2e-12

if __name__=='__main__':test()
