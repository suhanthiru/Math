"""Independent quadrature for the line proof, including endpoint and noncommuting examples.
Numerical challenge tests use doubles. Proof is in manuscript/line.tex.
"""
from cqc import I2,X,Z,fourier,gram,unit,proj,S,MI,info,random_vec,reduce
import numpy as np
import json, argparse
from scipy.special import roots_jacobi,entr
from functools import lru_cache

def root(X,d):
    w,u=np.linalg.eigh(X)
    if w[0]<=0:raise ValueError('positive definite input required')
    return (u*w**d)@u.conj().T
def tests(a,b,W,angles,n=160):
    # Integrate K_nu(t) f''(t), using a grid refined near each breakpoint.
    v=np.sqrt(1-a*a)
    m=W.trace().real
    V=root(b,-.5)
    ev=np.linalg.eigvalsh(V@W@V)
    if abs(ev).max()>v+1.e-8:raise ValueError("outside positivity region")
    d=len(b)
    rho=(np.kron(I2+a*Z,b)+np.kron(X,W))/2
    h=lambda x:entr((1+x)/2)+entr((1-x)/2)
    quan=h(np.hypot(a,m))+S(b)-S(rho)
    qU,rU=angles
    QR=[]
    for U,M in zip(angles,[np.eye(d),fourier(d)]):
        c=np.diag(M.conj().T@b@M).real
        u=np.diag(M.conj().T@W@M).real/c
        x=U[0];z=U[2]
        QR.append((c,u,x,z,h(x*m+z*a)-c@h(x*u+z*a)))
    marks=np.unique(np.r_[-v,v,m,ev,QR[0][1],QR[1][1]].clip(-v,v))
    l=marks[:-1];r=marks[1:];good=r-l>1.e-12
    l=l[good];r=r[good]
    off,weight=quad(n)
    t=(l[:,None]+(r-l)[:,None]*off).ravel()
    w=((r-l)[:,None]*weight).ravel()
    U=W-t[:,None,None]*b
    K=np.linalg.eigvalsh(U).clip(min=0).sum(1)-(m-t).clip(min=0)
    s=a*a+t*t
    T=np.arctanh(np.sqrt(s))/np.sqrt(s).clip(min=1e-25)
    fpp=(t*t/(1-s)+a*a*T)/s
    low=w@(K*fpp)
    ks=[];pcs=[];errors=[];ms=[]
    for c,u,x,z,mi in QR:
        k=(u-t[:,None]).clip(min=0)@c-(m-t).clip(min=0)
        pc=k*x*x/(1-(x*t+z*a)**2)
        ks.append(k);pcs.append(pc)
        errors.append(abs(w@pc-mi));ms.append(mi)
    return dict(quant=float(quan),kernel=float(low),measured=sum(ms),
                entropy_margin=float(quan-low),kernel_margin=float(low-sum(ms)),
                classical_error=max(errors),contraction_error=max(max(k-K) for k in ks),
                sum_error=float(max(ks[0]+ks[1]-np.sqrt(8/3)*K)),
                curvature_error=float(max((pcs[0]+pcs[1]-K*fpp)/(1+K*fpp))))
@lru_cache(None)
def quad(n):
    z,w=roots_jacobi(n,0,0)
    return (1+z)/2,w/2

def sample(seed,n):
    rng=np.random.default_rng(seed)
    b=gram(random_vec(rng,(n,n+1)))
    a=rng.uniform(0,.99);v=np.sqrt(1-a*a)
    V=np.linalg.qr(random_vec(rng,(n,n)))[0]
    if seed%6==0:
        V=np.linalg.eigh(b)[1]
    v0=rng.uniform(-.999,.999,size=n)*v
    if seed%5==0:v0[:2]=[-.998*v,.998*v]
    M=root(b,.5)@V
    W=(M*v0)@M.conj().T
    axes=np.linalg.qr(rng.normal(size=(3,3)))[0]
    return a,b,W,axes[:2]
def investigate(args):
    output=[]
    for i in range(args.count):
        n=[2,3,3,3,4,5][i%6]
        seed=719036+i
        a,b,W,u=sample(seed,n)
        d=tests(a,b,W,u,n=args.nodes)
        output.append(dict(n=n,seed=seed,**d))
    with open(args.output,'w') as f:
        for y in output: print(json.dumps(y),file=f)
    print(len(output),'line tests with',args.nodes,'nodes per subinterval')
    for group,title in [(output,'entropy comparison'),([y for y in output if y['n']==3],'qutrit contractions')]:
        print(title)
        for key in ('entropy_margin','kernel_margin','classical_error','sum_error','curvature_error'):
            print(key,min(x[key] for x in group),max(x[key] for x in group))
    if min(x['entropy_margin'] for x in output)<-1.e-7:raise ArithmeticError('inspect quadrature')
    if max(x['curvature_error'] for x in output if x['n']==3)>1.e-8:raise ArithmeticError('inspect curvature')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--count',type=int,default=300)
    p.add_argument('--nodes',type=int,default=72)
    p.add_argument('--output',default='results/line.jsonl')
    investigate(p.parse_args())
