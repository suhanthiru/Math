"""Perturb the full one-informative-setting equality family.
Compares the finite test, its exact curvature and an unproved test of separate
Schur powers. The last test is exploratory, not used in the paper.
"""
import argparse,json
from functools import lru_cache
import numpy as np
from scipy.special import roots_legendre
from scipy.optimize import minimize
from cqc import fourier,random_vec,unit,pack,unpack,save_matrix,gram,proj
from unbiased_radius import transverse,test_state,logmean

def anchor(seed,interior=False):
    rng=np.random.default_rng(seed)
    A=rng.dirichlet([.65]*3)
    d=rng.uniform(-1.,1.,size=3)
    U=np.eye(3,dtype=complex)
    if seed%4!=0:
        d[2]=d[1]
        U[1:,1:]=np.linalg.qr(random_vec(rng,(2,2)))[0] if seed%4==1 else np.array([[1,1],[1,-1]])/np.sqrt(2)
    if not interior:
        if seed%7==0:
            A[2]=0.;A/=A.sum()
        if seed%5==0:d[0]=1.
        if seed%11==0:d[1:]=-1.
        if seed%13==0:d[1:]=-d[0]
    else:
        A=.05+.85*A
        d*=.95
    return rng,A*(1+d)/2,A*(1-d)/2,U

def challenge(seed):
    rng,P,T,U=anchor(seed)
    R=U.conj().T@fourier(3)
    vals,C=transverse(np.diag(P),np.diag(T),R,details=True)
    E=np.divide(abs(C)**2,logmean(P[:,None],T),out=np.zeros_like(P[:,None]+T),where=(P[:,None]*T)>0).sum()
    b=(R.conj().T@np.diag(P+T)@R).diagonal().real
    c=C.trace();q=T.sum();p=P.sum()
    m=abs(c)**2/logmean(p,q)+2*(((R.conj().T@C@R).diagonal().real-c.real*b)**2/b).sum()
    k=vals[-1]
    if k>1.+2.e-12 or abs(m-k*E)>1.e-11:raise ArithmeticError((k,m,E,seed))
    D=np.sqrt(P[:,None]*T)
    Y=np.divide(C,D,out=np.zeros_like(C),where=D>0)
    Y=Y/np.linalg.norm(Y,2)
    if seed%3==1:Y=unit(random_vec(rng,(3,3)))
    e=.1
    A=np.empty((6,6),complex)
    A[:3,:3]=(U*P)@U.conj().T
    A[3:,3:]=(U*T)@U.conj().T
    A[:3,3:]=e*U@(D*Y)@U.conj().T
    A[3:,:3]=A[:3,3:].conj().T
    s=test_state(A)
    # At singularities use exact specified eigenbases to compute reference k.
    H=e*D*Y
    E1=np.divide(abs(H)**2,logmean(P[:,None],T),out=np.zeros_like(D),where=D>0).sum()
    margin=s['gap']-E1*(1.-k/(1-s["delta"]))
    if margin< -5.e-12:raise ArithmeticError((seed,margin))
    return dict(seed=seed,P=P.tolist(),T=T.tolist(),U=save_matrix(U),k=float(k),dual_error=float(abs(m-k*E)),margin=float(margin),gap=s['gap'],delta=s['delta'])

@lru_cache(None)
def quadrature(nodes):
    t,w=roots_legendre(nodes)
    z=(t+1)/2
    # concentrate near s=0
    s=(z/(1-z))**2
    return s,w*z/(1-z)**3

def ratio_function(P,T,U,ell,nodes=70):
    s,w=quadrature(nodes)
    p=P.sum();q=T.sum()
    L=1./np.sqrt(s[:,None]+P);V=1./np.sqrt(s[:,None]+T)
    A=L[:,:,None]*V[:,None,:]
    R=U.conj().T@fourier(3)
    b=(R.conj().T@np.diag(P+T)@R).diagonal().real
    S=2*(2*ell-1)
    m=S*(w@(((s+p)*(s+q))**(-ell)))
    D=np.sqrt(P[:,None]*T)
    def ratio(v):
        C=unpack(v,3)*D
        # Quantum 2ell moment and Frechet gradient divided by 2ell
        M=A*C
        B=M.conj().transpose(0,2,1)@M
        B1=np.linalg.matrix_power(B,ell-1)
        allG=S*((w[:,None,None]*A)*(M@B1)).sum(0)
        den=np.vdot(C,allG).real
        # marginal and register moment differences
        c=C.trace()
        x=2*c.real
        y=2*(R.conj().T@C@R).diagonal().real/b
        numG=(m*c*abs(c)**(2*ell-2)-2*x**(2*ell-1))*np.eye(3)+2*(R*y**(2*ell-1))@R.conj().T
        num=np.vdot(C,numG).real
        return -num/den, pack((num/den*allG-numG)*D*(2*ell/den))
    return ratio

def moment_trial(args):
    seed,ell=args
    rng,P,T,U=anchor(seed,True)
    vals,C=transverse(np.diag(P),np.diag(T),U.conj().T@fourier(3),details=True)
    y=unit(C/np.sqrt(P[:,None]*T))
    if seed%3==1:y=unit(random_vec(rng,(3,3)))
    if seed%3==0:y=np.eye(3)
    f=ratio_function(P,T,U,ell,72)
    out=minimize(f,pack(y),jac=True,method="L-BFGS-B",options=dict(gtol=1.e-9,ftol=1.e-14,maxiter=300))
    r=ratio_function(P,T,U,ell,160)(out.x)[0]
    return dict(seed=seed,ell=ell,P=P.tolist(),T=T.tolist(),U=save_matrix(U),C=save_matrix(unpack(out.x,3)*np.sqrt(P[:,None]*T)),
                k=float(vals[-1]),ratio=float(-r),refine_error=abs(float(out.fun-r)))

if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    p=argparse.ArgumentParser()
    p.add_argument('--count',type=int,default=1200)
    p.add_argument('--powers',type=int,default=0)
    p.add_argument('--workers',type=int,default=4)
    args=p.parse_args()
    if args.count:
        v=[challenge(152781+i) for i in range(args.count)]
        with open('results/transverse.jsonl','w') as dst:
            for d in v:print(json.dumps(d),file=dst)
        print(len(v),'anchors',max(d['k'] for d in v),max(d['dual_error'] for d in v),min(d['margin'] for d in v),flush=True)
    if args.powers:
        with ProcessPoolExecutor(args.workers) as pool,open('results/powers.jsonl','w') as dst:
            for ell in (1,2,3,5,10):
                v=list(pool.map(moment_trial,[(58731+i,ell) for i in range(args.powers)]))
                for d in v:print(json.dumps(d),file=dst,flush=True)
                a=max(v,key=lambda d:d['ratio'])
                print(ell,len(v),a['ratio'],a['refine_error'],a['seed'],flush=True)
