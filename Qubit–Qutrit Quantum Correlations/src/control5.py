"""A separate 2x5 control in the computational / Fourier measurement convention.
This file does not purport to reconstruct the ZQ factor. Angles and states are exact
expressions. 'certificate' uses Arb and the 4x4 model. 'build' uses the 10x10 state.
"""
import numpy as np
from cqc import X,Z,I2,info,unit,save_matrix
from flint import arb,ctx

def build(noise=0.):
    u=unit([0,1,0,0,1])
    c=-(1+np.sqrt(5))/4
    v=unit([1,0,c,c,0])
    V=np.stack([u,v],axis=1)
    a=(5-np.sqrt(5))/10
    b=np.sqrt(1-a*a)
    ZA=(Z+X)/np.sqrt(2); XA=(Z-X)/np.sqrt(2)
    ZB=a*Z+b*X; XB=b*Z-a*X
    model=(np.kron(I2+.6*ZA,I2)+.075*np.kron(ZA,ZB)+.45*np.kron(XA,XB))/4
    W=np.kron(I2,V)
    return (1-noise)*W@model@W.T+noise*np.eye(10)/10

def H(ps):
    return -sum(t*t.log() for t in ps if not t.is_zero())

def certificate(bits):
    ctx.prec=bits
    a=(5-arb(5).sqrt())/10; b=(1-a*a).sqrt()
    r=arb(3)/5; g=arb(3)/40; c=arb(9)/20
    eig=[arb(j)/160 for j in (73,67,13,7)]
    aq=[(1+i*r)/2 for i in (-1,1)]
    am=[(1+i*r/arb(2).sqrt())/2 for i in (-1,1)]
    qmi=H(aq)+arb(2).log()-H(eig)
    p=[(1+i*(r+j*(g*a+c*b))/arb(2).sqrt())/4 for i in (-1,1) for j in (-1,1)]
    mi=H(am)+arb(2).log()-H(p)
    gap=qmi-2*mi
    if not (-arb(694)/10**6 < gap and gap < -arb(693)/10**6):
        raise ArithmeticError('unexpected sign or insufficient precision')
    print(f'{bits} bits\nI(A:B) = {qmi}\nI_Q = I_R = {mi}\nG = {gap}')
    return qmi,mi,gap

if __name__=='__main__':
    for bits in [192,256]:
        certificate(bits)
    for e in [0.,1.e-5]:
        rho=build(e)
        print('noise',e,'10x10 direct floating-point',info(rho))
