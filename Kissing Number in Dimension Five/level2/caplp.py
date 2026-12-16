import numpy as np
from scipy.optimize import linprog
def U(x,n):
    a=np.ones_like(x);b=2*x
    yield b/2
    for k in range(2,n+1):
        a,b=b,2*x*b-a
        yield b/(k+1)
def val(m,L=20,n=2001):
    x=np.linspace(-1,m,n)
    p=linprog(np.ones(L),A_ub=np.asarray(list(U(x,L))).T,b_ub=-np.ones(n))
    if not p.success:return np.inf,{}
    return 1+p.fun,{j+1:round(float(q),5) for j,q in enumerate(p.x) if q>1.e-7}
if __name__=='__main__':
    for a in [128,127,126,124,120,114,104,96,88,80,70,64,144,155,164,176,180,181,184,192,199,203,210,222]:
        t=(32768-a*a)/(65536-a*a)
        v,d=val(t,18)
        print(a,round(a/256,5),round(t,5),round(v,6),d)
