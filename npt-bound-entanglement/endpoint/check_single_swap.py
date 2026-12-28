"""Independent checks of the first odd swap level on two-planes."""
from itertools import product,permutations
from math import prod
from fractions import Fraction
import numpy as np
from check_adaptive import frame,z,norm2
def distribution(U,dims):
    # Conditional on the alternating qubit label, start with a unit wedge.
    N=prod(dims)
    x,y=U.reshape(N,2).T
    W=(np.outer(x,y)-np.outer(y,x))/np.sqrt(2.)
    n=len(dims)
    L=W.reshape(dims+dims)
    def test(i,w):
        if i==n:return [norm2(w)]
        a=w.swapaxes(i,n+i)
        return test(i+1,(w+a)/2)+test(i+1,(w-a)/2)
    p=np.array(test(0,L))
    bits=np.array(list(product([0,1],repeat=n)))
    return p,bits
def correlations(U,dims):
    X=U.reshape(dims+(2,))/np.sqrt(2.)
    pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
    pur=[];rate=[];s=[]
    for i,d in enumerate(dims):
        M=np.moveaxis(X,i,0).reshape(d,-1,2)
        R=np.einsum('ija,kjb->iakb',M,M.conj())
        Z=np.trace(R,axis1=1,axis2=3)
        T=np.einsum('iakb,pba->pik',R,pauli)
        a=np.linalg.eigvalsh(T)
        s.append(np.abs(a).sum(axis=1)**2)
        pur.append(norm2(Z))
        rate.append(.5-norm2(Z)+norm2(R))
    return np.array(pur),np.array(rate),np.array(s)
def verify():
    assert __debug__
    err=0.;cnt=0
    def same(a,b):
        nonlocal err
        err=max(err,float(np.max(abs(a-b))))
    def ge(a,b):
        nonlocal err
        err=max(err,float(b-a))
    for d,top in [(2,7),(3,5),(4,4)]:
        for n in range(2,top+1):
            dims=(d,)*n
            lo=1.
            for h in range(5):
                U=frame(d**n)
                if h==0:
                    U*=0;U[0,0]=U[-1,1]=1
                p,bits=distribution(U,dims)
                k=bits.sum(1)
                one=p[k==1].sum()
                same(p.sum(),1.)
                same(p[k%2==0].sum(),0.)
                beta=(d+2)/(4*d)
                ge(one,n/2*beta**(n-2))
                if d==2 and h==0:same(one,n/2**(n-1))
                pur,r,s=correlations(U,dims)
                same(p@bits,r)
                if n>=3:
                    for a in permutations(range(n),3):ge(1.,s[a[0],0]+s[a[1],1]+s[a[2],2])
                    ge(n-r.sum(),n/4+pur.sum()/2)
                if n>2:ge((n-1)*one,(n-1)/2*beta**(n-3)*(n-r.sum()))
                # General filter on the qubit label changes the wedge by det.
                M=z(2,2)
                p2,_=distribution(U@M,dims)
                same(p2,p*abs(np.linalg.det(M))**2)
                lo=min(lo,one)
                cnt+=1
            print('d',d,'n',n,'least measured',lo,'uniform lower',n/2*((d+2)/(4*d))**(n-2),flush=True)
    assert Fraction(4,2)*Fraction(5,12)**2==Fraction(25,72)
    print('total',cnt,'largest discrepancy',err,flush=True)
    assert err<1.e-10
if __name__=='__main__':verify()
