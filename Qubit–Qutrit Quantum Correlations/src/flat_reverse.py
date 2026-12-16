"""Reverse one-ray Fisher exclusion for all q-flat bases."""
from flat_fisher import *
from binary_odd import spectral
def rev(B,k=.215,kind='log',real=False,ret=False):
    F,J=matrices(real)
    p=B[0,0]
    a,U=eigh(B)
    L=spectral(a,U,kind)
    G=np.concatenate([(P-p*I)[None],F-dot(F,B)[:,None,None]*I])
    X=(adj(U)@G@U).reshape(len(G),9)
    M=cov(B,F)
    Y=(X.conj()@(L.ravel()*X).T).real
    D=M/k-Y[1:,1:]
    b=p*(1.-p)-Y[0,0]
    g=Y[0,1:]
    y,j,f=secular(D,g,J)
    if ret:return b,y,j,f
    return (b-y)/(p*(1-p))

def slope(B,kind='log',real=False):
    a=1.e-14;b=1.-1.e-11
    for _ in range(38):
        k=.5*(a+b)
        if rev(B,k,kind,real)>0:a=k
        else:b=k
    return (a+b)*.5
