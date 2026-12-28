"""Integer checks of the shared-projector condition and its scope."""
from itertools import product
from math import prod
import numpy as np
import flint

def ct(words,k=4):
    x=np.zeros((3,)*k,dtype=np.int64)
    for w in words:x[tuple(map(int,w))]+=1
    return x.ravel()


def form(X,Y,k):
    # Integer 2^k times the polarization on real input.
    dims=(3,)*(2*k)
    ans=0
    for keep in product((0,1),repeat=k):
        U=X.reshape(dims)
        V=Y.reshape(dims)
        m=k
        for i in reversed(range(k)):
            if keep[i]:
                U=np.trace(U,axis1=i,axis2=m+i)
                V=np.trace(V,axis1=i,axis2=m+i)
                m-=1
        ans+=(-1)**(k-m)*2**m*sum(int(a)*int(b) for a,b in zip(U.ravel(),V.ravel()))
    return ans


def params(u,v,k):
    X=np.outer(u,u)
    Y=np.outer(v,v)
    D=np.outer(u,v)
    return tuple(form(a,b,k) for a,b in [(X,X),(Y,Y),(X,Y),(D,D),(D,D.T)])


def rank(X):
    return flint.fmpz_mat(*X.shape,list(map(int,X.ravel()))).rank()


def support(e,u,k):
    # Independence of all six fibers proves full one-site rank for
    # every complex nonzero linear combination of the two vectors.
    Y=np.stack([e,u]).reshape((2,)+(3,)*k)
    return [rank(Y.swapaxes(1,1+i).reshape(6,-1)) for i in range(k)]


def inspect(e,u,v,k=4,verify=True):
    p,q,r,a,b=params(u,v,k)
    z=a-abs(b)-r
    print('input',p,q,r,a,b,'slack test',z,z*z-p*q,flush=True)
    if verify:
        assert z>0 and z*z>p*q
        assert rank(np.stack([e,u,v]))==3
        for s in [u,v]:
            h=support(e,s,k)
            print('stacked fiber ranks',h)
            assert min(h)==6
    return z,z*z-p*q


if __name__=='__main__':
    e=ct(['0012','1120','2201','0000','1212'])
    u=ct(['0000']*3+['1111','2222'])
    v=ct(['1212']*3+['2020','0101'])
    inspect(e,u,v)
    assert form(np.outer(e,e),np.outer(u,v),4)==144
    assert params(u,v,4)==(729,729,121,1480,0)
    print('nonzero cross',144)
    x=ct(['0000','1111','2222'])
    y=ct(['0120','1201','2012'])
    z,s=inspect(e,x,y,4,False)
    assert params(x,y,4)==(105,105,-3,60,0) and s<0
    print('sufficient inequality fails on the second pair')


def transverse():
    k=4
    e=ct(['0012','1120','2201','0000','1212'])
    f=ct(['0001','1122','2210'])
    u=ct(['0000']*3+['1111','2222'])
    v=ct(['1212']*3+['2020','0101'])
    y=7*e+f
    D=np.outer(e,y)
    E=np.outer(u,v)
    assert rank(np.stack([e,y,u,v]))==4
    for a,b in [(e,u),(y,v)]:
        assert min(support(a,b,k))==6
    def bounds(X,a,b):
        Y=np.outer(a,a)+np.outer(b,b)
        q=form(X,X,k)
        r=abs(form(X,X.T,k))
        w=form(Y,Y,k)
        return q,r,w,2*(q+r)+w,2*(q-r)+w
    A,B=bounds(D,e,f),bounds(E,u,v)
    assert A==(10753,10633,328,43100,568)
    assert B==(1480,0,1700,4660,4660)
    assert form(D,E,k)==1008
    z=4*A[0]*B[0]-1165*(A[3]+A[4])
    disc=z*z-4*1165**2*A[3]*A[4]
    assert z==12784540 and disc==30540647891600
    print('transverse',A,B,'cross',form(D,E,k),'rank 4, fiber ranks 6')
    print('strict test',z,disc)


if __name__=='__main__':transverse()

