"""Search mixtures of k pure product terms with variable weights and phases.
Column scales encode probabilities. Uses the independently tested Gram gradient.
"""
import argparse,json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import minimize
from cqc import *
from search import grad
from interval_gram import evaluate,ctx

def columns(v,n,k):
    A=unpack(v[:4*k],2);B=unpack(v[4*k:],n)
    W=(A[:,None,:]*B[None,:,:]).reshape(2*n,k)
    return A,B,W

def cost(v,n,k,opts):
    A,B,W=columns(v,n,k)
    y,g=grad(pack(W),n,*opts)
    G=unpack(g,2*n).reshape(2,n,k)
    return y,np.r_[pack(np.einsum('ijk,jk->ik',G,B.conj())),pack(np.einsum('ijk,ik->jk',G,A.conj()))]

def job(args):
    seed,n,k,mode,it=args
    rng=np.random.default_rng(seed)
    A=random_vec(rng,(2,k));B=random_vec(rng,(n,k))
    if seed%3==0:
        U=np.c_[ket(n),unit([0.]+[1.]*(n-1))]
        B=U@random_vec(rng,(2,k))+.005*B
        A=A.real+.02*A
    elif seed%3==1:
        a=rng.normal(size=2);a=a/np.linalg.norm(a)
        A=a[:,None]+rng.uniform(.02,.3)*A
        B[:,0]=ket(n)
        B[:,1]=fourier(n)[:,0]
    else:
        A[:,0]=ket(2)
        A[:,1]=unit([1.,1.])
        B[:,0]=ket(n)
        B[:,1]=unit([0.]+[1.]*(n-1))
        B[:,2:]*=.1
    A/=np.linalg.norm(A,axis=0,keepdims=True)
    B/=np.linalg.norm(B,axis=0,keepdims=True)
    p=rng.dirichlet([.55]*k)
    v=np.r_[pack(A*p**.25),pack(B*p**.25)]
    opts={'free':(1.,0.,0.,0.),'balanced':(1.,.016,.11,.002),
          'strong':(1.,.17,.27,.02),'ratio':(.985,.025,.11,.005)}[mode]
    o=minimize(cost,v,args=(n,k,opts),jac=True,method="L-BFGS-B",
      options=dict(maxiter=it,ftol=3.e-15,gtol=5.e-10,maxcor=20))
    A,B,W=columns(o.x,n,k)
    u=np.linalg.norm(W,axis=0)**2
    r=gram(W);a,b=reduce(r)
    return dict(seed=seed,n=n,k=k,mode=mode,success=bool(o.success),iters=int(o.nit),weights=(u/u.sum()).tolist(),
        v=o.x.tolist(),**info(r),x=float(np.trace(a@X).real),z=float(np.trace(a@Z).real),beig=np.linalg.eigvalsh(b).tolist())

def exactcols(v,n,k):
    # Products of complex decimals have terminating decimal coordinates.
    from decimal import Decimal,localcontext,Inexact
    with localcontext() as ct:
        ct.prec=1600
        ct.traps[Inexact]=True
        w=[Decimal(str(t)) for t in v]
        def get(i,j):
            a=w[i*k+j];u=w[(i+2)*k+j]
            return a,u
        def product(i,l,j):
            a,u=get(i,j)
            b=w[(4+l)*k+j];t=w[(4+n+l)*k+j]
            return str(a*b-u*t),str(a*t+u*b)
        return {name:[[product(i,l,j)[h] for j in range(k)] for i in range(2) for l in range(n)] for h,name in enumerate(('re','im'))}

def verify_file(path='results/separable.jsonl',output='results/separable-intervals.jsonl',count=None):
    checked=[]
    for line in open(path):
        row=json.loads(line,parse_float=str)
        if row['n']!=3:continue
        n,k=row['n'],row['k']
        F=exactcols(row['v'],n,k)
        for bits in [192,320,512,768]:
            ctx.prec=bits
            try:
                v=evaluate(F)
                if v[-1]>0:break
            except (ValueError,ArithmeticError,RuntimeError):pass
        else:raise ArithmeticError(row['seed'])
        checked.append(dict(seed=row['seed'],bits=bits,gap=v[-1].str(28)))
    if not checked or len({r['seed'] for r in checked})!=len(checked):
        raise ValueError('missing or duplicated results')
    if count is not None and len(checked)!=count:
        raise ValueError('wrong number of separable target states')
    Path(output).parent.mkdir(parents=True,exist_ok=True)
    with open(output,'w') as f:
        for row in checked:print(json.dumps(row),file=f)
    print(len(checked),'positive target intervals',flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--starts',type=int,default=20)
    p.add_argument('--steps',type=int,default=650)
    p.add_argument('--verify',action='store_true')
    a=p.parse_args()
    if a.verify:return verify_file(output='tmp/separable-intervals.jsonl',count=384)
    rng=np.random.default_rng(694)
    for k in [3,4,6]:
        v=rng.normal(size=10*k);g=rng.normal(size=len(v))
        opt=(1.,.04,.3,.02);h=2.e-6
        d=(cost(v+h*g,3,k,opt)[0]-cost(v-h*g,3,k,opt)[0])/(2*h)
        if abs(cost(v,3,k,opt)[1]@g-d)>5.e-7:raise ArithmeticError('check derivative')
    with ProcessPoolExecutor(a.workers) as ex,open('results/separable.jsonl','w') as f:
        for n,ks in [(3,[3,4,5,6]),(5,[3,4])]:
            for k in ks:
                for m,mode in enumerate(['free','balanced','strong','ratio']):
                    v=list(ex.map(job,[(168201+10000*n+500*k+100*m+i,n,k,mode,a.steps) for i in range(a.starts)]))
                    for r in v:print(json.dumps(r),file=f,flush=True)
                    y=min(v,key=lambda d:d['gap'])
                    print(n,k,mode,y['gap'],y['seed'],y['quant'],y['q'],y['r'],flush=True)
    verify_file()
if __name__=='__main__':main()
