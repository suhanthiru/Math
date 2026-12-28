"""Exact and finite checks of fixed-sharp-interval.md. Python 3, NumPy."""
from fractions import Fraction as F
from itertools import product
from math import prod
import numpy as np
import check_sharp_margin as m
from check_sharp_margin import eq,ge,normsq,iso,z,val,partial
from check_sharp_window import outer,kron,eye
def constants():
    T=F(543,1579)
    Z=T/(1-T)
    rho=(3*T-1)/(3-T)
    gamma=Z*(1/rho-1)
    delta=F(1,10**9)
    r=F(1,2)
    assert 4*delta<Z-r and r+delta<=F(51,100)
    assert (r+delta)/(1+r+delta)==F(500000001,1500000001)
    assert gamma==F(1086,25)
    K=4*gamma/(Z-r)
    a=1+F(11,2)*8240
    assert a==45321 and K==F(4500384,625)
    assert K*a+18*8240+F(2,3)==F(612163811042,1875)<1/(2*delta)
    for j in range(1,101):
        assert 2*j*F(13,25)**(j-1)<=4
    for delta in (F(0),F(1,10**9),F(1,500),F(1,100)):
        zz=r+delta
        mu=3*zz/(1+zz)-1
        assert 0<=mu<=F(1,5)
        assert zz*(1-mu)/(1+mu)==r-delta/3
def local():
    D=np.diag(eye.ravel())
    O=np.eye(9)-D
    swap=np.eye(9).reshape(3,3,3,3).transpose(0,1,3,2).reshape(9,9)
    pair=np.zeros((9,9),complex)
    for i,j in product(range(3),repeat=2):
        if i<j:
            for w in (1,-1,1j,-1j):
                pair+=outer(np.kron(eye[i]+w*eye[j],eye[i]-w*eye[j]))/4
    assert np.array_equal(pair,2*D+O-swap+D)
    checks=0
    for zz in (F(1,2),F(500000001,10**9),F(251,500),F(51,100)):
        for a,b,c,d in product(range(3),repeat=4):
            i=a*3+b
            j=c*3+d
            S=lambda x:(1+x)*(i==j)-x*((a,b)==(d,c))
            s=S(zz)
            o=int(O[i,j])
            assert s-F(3,4)*o==F(3,8)*int(pair[i,j].real)+F(1,4)*S(4*zz-F(3,2))
            assert s-F(3,2)*o==(a==b and i==j)+(zz-F(1,2))*o-zz*int((swap-D)[i,j])
            checks+=1
    return checks
def form(C,n,zz):
    W=C.reshape((3,)*(2*n)).transpose([a for j in range(n) for a in (j,n+j)]).reshape((9,)*n)
    V=W
    U=W
    loc=(1+zz)*np.eye(9)-zz*outer(eye)
    rest=loc-1.5*(np.eye(9)-np.diag(eye.ravel()))
    for i in range(n):
        V=np.moveaxis(np.tensordot(loc,V,axes=(1,i)),0,i)
        U=np.moveaxis(np.tensordot(rest,U,axes=(1,i)),0,i)
    return np.vdot(W,V).real,np.vdot(W,U).real,normsq(U-V)
def trial(n,i):
    N=3**n
    h=i%n
    ix=np.indices((3,)*n).reshape(n,N)
    J=np.count_nonzero(np.delete(ix,h,axis=0),axis=0)
    sval=np.array([1.,[0.,.23,1.][i%3],0.])
    if i%8==0:sval*=0
    a=sval[ix[h]]
    w=sval.sum()
    Y=np.diag((J==0)*a)
    u,v=iso(N),iso(N)
    if i%4==0:C=(u*np.array([1.,.43]))@v.conj().T
    elif i%4==1:C=Y.copy()
    else:
        e=1.e-5 if i%4==2 else .05
        U=eye[:,:2]
        f=kron([U if k==h else U[:,:1] for k in range(n)])
        C=((f+e*u)*sval[:2])@(f+e*v).conj().T
    p,l,_=val(C)
    E=C-Y
    for delta in (0.,1e-9,1e-5,.002):
        zz=.5+delta
        t=zz/(1+zz)
        qy,ry,res=form(Y,n,zz)
        eq(qy,ry)
        eq(res,0.)
        qc,rc,_=form(C,n,zz)
        qe,re,_=form(E,n,zz)
        eq(qc,partial(C,(3,)*n,[t]*n)/(1-t)**n)
        eq(qc-rc,qe-re)
        ge(4*normsq(E),abs(re))
        D=l-w*w
        if w:
            Z=np.where(J==0,1.,(-zz)**J*(1-a/(t*w)))
            D-=2*w*np.vdot(Z,np.diag(E)).real
        G=qc-(1+zz)*p+zz*l
        eq(G,qe-(1+zz)*normsq(E)+zz*D)
        if not delta:
            L0=qc-rc
            R0=re
            D0=D
            G0=G
            ge(L0,0.)
        else:
            lam=(1-4*delta/(543/1036-.5))**(1086/25)
            ge(qc-rc,lam*L0)
            ge(16*delta*normsq(E),abs(re-R0))
            ge(zz*D,(.5-delta/3)*D0)
            ge(G,G0-(1-lam)*L0-17*delta*normsq(E)-delta/3*D0)
            if delta<=1.e-9:ge(G,.5*G0)
if __name__=='__main__':
    assert __debug__
    constants()
    print('exact scalar controls passed')
    print('exact local matrix entries',local())
    for n in (2,3,4):
        for i in range(24):
            trial(n,i)
        print(n,'qutrits, 24 cases at four parameters, worst discrepancy or negative slack',m.worst)
    assert m.worst<1.e-10
    print('passed')
