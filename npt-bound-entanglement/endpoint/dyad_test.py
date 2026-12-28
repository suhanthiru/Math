"""Evaluate the optimized dyad comparison. Numerical calculations only."""
import numpy as np
import itertools as it

pauli=np.array([[[1,0],[0,1]],[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
eta=np.diag([1.,-1.,-1.,-1.])


def op(X,k=4):
    X=X.reshape((3,)*(2*k))
    for i in range(k):
        T=np.trace(X,axis1=i,axis2=i+k)
        C=np.einsum('ab,...->ab...',np.eye(3),T)
        X=X-.5*np.moveaxis(C,(0,1),(i,i+k))
    return X.reshape(3**k,3**k)


def facts(u,v,k=4):
    U=np.column_stack([u,v])
    D=np.outer(u,v.conj())
    X=op(D,k)
    q=np.vdot(D,X).real
    h=abs(np.vdot(D.conj().T,X))
    assert q>0
    A=U@pauli@U.conj().T
    B=np.stack([op(x,k) for x in A])
    Q=(A.reshape(4,-1).conj()@B.reshape(4,-1).T).real
    d,V=np.linalg.eigh(Q)
    assert min(d)>-1.e-9*q
    Z=(V*np.sqrt(np.maximum(0,d)))@V.T
    m=max(0.,np.linalg.eigvalsh(Z@eta@Z)[-1])/4
    p=np.array([(q+h)/2,(q-h)/2])
    assert min(p)>-1.e-9*q
    return q,np.sqrt(np.maximum(0.,p)+m),D,X


def comparison(u,v,w,z,k=4):
    """Return the normalized upper estimate and the observed ratio."""
    q,a,D,_=facts(u,v,k)
    s,b,_,X=facts(w,z,k)
    return (a@b)/np.sqrt(q*s),abs(np.vdot(D,X))/np.sqrt(q*s)


if __name__=='__main__':
    from check_shared import ct
    e=ct(['0012','1120','2201','0000','1212'])
    f=ct(['0001','1122','2210'])
    u=ct(['0000']*3+['1111','2222'])
    v=ct(['1212']*3+['2020','0101'])
    ratio,obs=comparison(e,7*e+f,u,v)
    print('transverse',ratio,obs)
    assert obs<=ratio<1
    rng=np.random.default_rng(8031)
    count=0
    for k in [1,2,3,4]:
        for j in range(36):
            def rand():
                return rng.normal(size=3**k)+1j*rng.normal(size=3**k)
            w=rand()
            y=w if j%3==0 else rand()
            ratio,obs=comparison(w,y,rand(),rand(),k)
            assert obs<=ratio+1.e-8
            count+=1
    print('checked',count,'complex pairs')
