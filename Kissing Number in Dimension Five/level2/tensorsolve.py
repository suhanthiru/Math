"""Check inexact-preconditioner search against a float64 CPU solve."""
import numpy as np
from tensorrows import TensorRows,DeviceSystem
from ipm import Cone,Scaling,Equations,Rows
from model import Kernel
def test(d1=8,d2=10,m=2017):
    K=Kernel(d1,d2)
    cone=Cone(K.blocks,K.n+9)
    r=np.random.default_rng(141217)
    A=r.normal(size=(m,cone.n))
    N=TensorRows(A.shape,chunk=832,block=320,digits=7,width=512)
    N.put(slice(0,m),A)
    D=r.uniform(.1,.8,size=m)
    p,y=cone.init(r.normal(size=cone.n),.05,1.7)
    sc=Scaling(cone,p,y)
    b=r.normal(size=cone.n)
    eq=DeviceSystem(N,sc,D,reg=0)
    s=eq.trisol(b)
    ref=Equations(Rows(A),sc,D).trisol(b)
    err=A.T@(D*(A@s))+sc.apply(s)-b
    print('residual',abs(err).max(),'max solve difference',abs(s-ref).max(),'times',N.stats)
    assert abs(err).max()<2.e-10 and abs(s-ref).max()<1.e-11
if __name__=='__main__':test()
