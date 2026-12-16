"""For fixed middle score t and extremes -1 and +1, estimate the coefficient
in K_beta(H) >= V_F(H) + coefficient * V_Q(H).
Use the Simpson (2/3) bound on the logarithmic mean. Coordinates
are in the F basis, and indefinite S is allowed.
"""
from sos_cov import matrices
import numpy as np
import argparse,json
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
H,C,D,E,_,_,_=matrices()
I=np.eye(3)
def matvec(a,b):
    return np.einsum('...ij,ji->...',a,b).real
def fct(v,t,fac=2/3,detail=False):
    n=np.linalg.norm(v[:9])
    S=(v[:9]/n@H.reshape(9,9)).reshape(3,3)
    B=S@S
    d=np.cos(v[-1])*E[0]+np.sin(v[-1])*E[1]
    F=np.diag([-1,t,1])
    d=d-matvec(d,B)*I
    F=F-matvec(F,B)*I
    def sym(x):
        return (x+x.conj().T)/2
    def pair(x,y,skew=0.):
        m=sym(x@y)
        g=2*((1-skew)*sym(m@S)+skew*sym(x@S@y))
        return matvec(g,S)/2,g
    V,dv=pair(d,d)
    M,dm=pair(d,d,fac)
    N,dn=pair(d,F,fac)
    f=F.diagonal()
    L=.5*fac*(f-f[:,None])**2*S
    l,dl=matvec(S,L),2*L
    l+=1.e-15
    V+=1.e-15
    y=M+N*N/l
    g=(dm+2*N/l*dn-(N/l)**2*dl-y/V*dv)/V
    h=-np.sin(v[-1])*E[0]+np.cos(v[-1])*E[1]
    dt=(2*pair(d,h,fac)[0]+2*N/l*pair(h,F,fac)[0]-2*y/V*pair(d,h)[0])/V
    if detail:
        return dict(coef=V/y,shape=t,fac=fac,V=V,M=M,N=N,l=l,
          spec=np.linalg.eigvalsh(S).tolist(),v=v.tolist(),p=B.diagonal().real.tolist())
    return -y/V,-np.r_[matvec(H,g-matvec(g,S)*S)/n,dt]
def work(job):
    t,k,fac=job
    rng=np.random.default_rng(k)
    v=rng.normal(size=10)
    if k%3<2:v[:3]+=3
    u=rng.normal(size=10)
    a=1.e-5
    f=lambda v:fct(v,t,fac)
    if abs((f(v+a*u)[0]-f(v-a*u)[0])/(2*a)-u@f(v)[1])>1.e-6:raise ValueError('gradient')
    o=minimize(f,v,jac=True,method='BFGS',options={'maxiter':200,'gtol':1.e-8})
    return dict(k=k,it=o.nit,**fct(o.x,t,fac,True))
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--fac',nargs='+',type=float,default=[2/3])
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--starts',type=int,default=32)
    ps.add_argument('--angles',nargs='+',type=float,default=[0.,.05,.1,.2,.3,.4,.5,.6,.7,.8,.9])
    args=ps.parse_args()
    with ProcessPoolExecutor(args.workers) as pool,open('results/shape.jsonl','w') as out:
        for fac in args.fac:
            for t in args.angles:
                rows=list(pool.map(work,[(t,38752+k,fac) for k in range(args.starts)]))
                for r in rows:print(json.dumps(r),file=out,flush=True)
                a=min(rows,key=lambda r:r['coef'])
                print(t,a['coef'],a['l'],np.round(a['spec'],5),np.round(a['p'],5),flush=True)
