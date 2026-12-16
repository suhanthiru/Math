from scipy.optimize import differential_evolution
import numpy as np
from coherence_relax import ff,T
def h(x,z):
    # twice interaction
    return 2*(ff(x*x+z*z)-ff(x*x)-ff(z*z))
r,q=np.polynomial.legendre.leggauss(28)
r=(r+1)/2;q=q/2*r*r
def residual(v,detail=False,kind=0,angs=False):
    p,x1,x2,z1,z2,u=v[:6]
    if kind in [0,1]:p=p*.3333
    ca=v[6] if angs else 1.
    x2*=x1
    a=1-p
    z1*=np.sqrt(1-x1*x1)
    z2*=np.sqrt(1-x2*x2)
    x=p*x1+a*x2
    z=np.sqrt(max(0.,(p*z1+a*z2)**2-2*p*a*z1*z2*(1-ca)))
    e=(h(x,z)-p*h(x1,z1)-a*h(x2,z2))/(p*a*(x1-x2)**2)
    b1=z1/(1-(x1*r)**2)
    b2=z2/(1-(x2*r)**2)
    M=q@(b1*b1+b2*b2+2*b1*b2*ca)
    P=[p,a][kind%2]
    r0=(1+u)/(1-u)
    w=q@(b2**2 if kind%2==0 else b1**2)
    a0=q@(b1**2 if kind%2==0 else b2**2)
    cfrac=q@((b1+b2)**2)
    phi=4*(T(u*u)-1+M/4)/((1-u)*(T(u*u)+M/4))
    top=phi+4*r0*w/(1+w)
    other=2*M/(1+M/4)
    first=M/(1+.5*M)
    if kind<2: J=min(top,other)
    elif kind<4:J=min(top,first/(1-P),other) if False else first/(1-P)
    elif kind<6:J=min(top,other) if P<=1/3 else first/(1-P)
    elif kind<8:J=min(M/(1+M/2)+1.3*w/(1+w),2*M/(1+M/4)) if P<=1/3 else first/(1-P)
    elif kind<10:J=M*2/(1.+.25*M)
    elif kind<12:J=first*1.5 if P>=1/3 else first+1.5*w/(1+w)
    J=J/(1+J)
    if detail:return dict(p=p,x1=x1,x2=x2,z1=z1,z2=z2,u=u,ca=ca,J=J,M=M,e=e,ratio=e/J)
    return (1.e-8-e)/(J+1.e-8)
def run(k):
    o=differential_evolution(lambda v:residual(v,False,k,True),[(1.e-4,.9999),(.0001,.999),(-1,.999),(0.,1.),(.0001,1.),(-.99,0.),(-1,1.)],seed=33651+k,popsize=10,maxiter=95,tol=1.e-7)
    print(k,{a:float(b) for a,b in residual(o.x,True,k,True).items()},flush=True)
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(4) as pool:list(pool.map(run,[0,1,4,5,6,7,8,9,10,11]))
