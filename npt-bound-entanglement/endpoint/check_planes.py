"""Independent integer check of resolved conditional determinants on qutrits."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod
import numpy as np
from check_slice_kernels import gram,integer,norm2,fro2

def moment(Q):
    # R=Q transposed on the second side. Positions 0,1 for X and 2,3 for Y.
    R=Q.reshape((3,)*4).transpose(0,3,2,1)
    Y=np.einsum('acAC,bdBD->abcdABCD',R,R)
    def val(p):
        return Y.transpose(p+(4,5,6,7)).reshape(81,81).trace()
    D=L=0j
    for a,b,c in permutations(range(3)):
        v=val((a,b,c,3))-val((a,b,3,c))
        L+=v
        if c==2:D+=v
    return integer(D),integer(L)

def check(Q):
    D,L=moment(Q)
    R=Q.reshape((3,)*4)
    assert D==integer(np.trace(Q))**2+fro2(R.trace(axis1=1,axis2=3))-fro2(R.trace(axis1=0,axis2=2))-fro2(Q)
    per=par=maxdet=0
    z=[0]+[i*j for i in (1,2) for j in (1,-1,1j,-1j)]
    w=[12]+[8]*4+[1]*4
    for ix in product(range(9),repeat=3):
        x=np.array([z[i] for i in ix],complex)
        wt=prod(w[i] for i in ix)
        K=np.einsum('i,ijkl,k->lj',x.conj(),R,x)
        assert np.array_equal(K,K.conj().T)
        t=integer(np.trace(K))
        e=(t*t-fro2(K))//2
        y=K@x
        h=t*integer(np.vdot(x,y))-fro2(y)
        d=fro2(x)*e-h
        assert h>=0 and d>=0
        per+=wt*d
        par+=wt*h
        if fro2(x):maxdet=max(maxdet,F(d,fro2(x)**3))
    Dper=5*D-2*L
    assert par==48**3*L and 2*per==48**3*Dper,(par,48**3*L,2*per,48**3*Dper)
    assert maxdet<=F(3,20)*Dper
    return D,L,Dper

def run():
    for j in range(4):
        moment_u=F(2,(j+1)*(j+2))
        assert F(1,4)*0**j+F(25,36)*F(2,5)**j+F(1,18)==moment_u
    rng=np.random.default_rng(145632)
    def draw(n,m):return rng.integers(-1,2,(n,m))+1j*rng.integers(-1,2,(n,m))
    n=0
    for j in range(6):
        A,B=draw(81,2),draw(81,2)
        if j==0:
            A=np.kron(np.eye(3)[:,:2],draw(27,1))
            B=np.kron(np.eye(3)[:,:2],draw(27,1))
        if j==1:
            A[:27]=0
            B[54:]=0
        C=A@B.conj().T
        first=[]
        for T in [C,C.conj().T]:
            for i in range(4):
                X=np.moveaxis(T.reshape((3,)*8),(i,i+4),(0,1)).reshape(9,27,27)
                Q=gram(X,3)
                assert max(abs(Q.real).flat)+max(abs(Q.imag).flat)<2**20
                U=check(Q)
                if not j:assert U==(0,0,0)
                n+=1
                if not i:first.append(U)
        print('case',j,'D,L,Dper at first site both orders',first)
    print('passed',n,'checks of 729 nodes and 4 scalar cubature identities')

if __name__=='__main__':run()
