"""One binary qutrit readout. Minimize lower bounds on the two
remainders over longitudinal changes for fixed real qutrit marginal.
Positivity of the two perturbed blocks is not imposed.
No negative value of this auxiliary problem is itself a violation.
"""
import numpy as np
from coherence_relax import mean,ff,T
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import json,argparse

I=np.eye(3)
J=I[[0,1,1],:2]
R=np.array([[1,1,1],[np.sqrt(2),-np.sqrt(.5),-np.sqrt(.5)],[0,np.sqrt(1.5),-np.sqrt(1.5)]])/np.sqrt(3)
bases=np.array([I[[1]].T@I[[1]]-I[[2]].T@I[[2]]]+[
 np.outer(I[i],I[j])+np.outer(I[j],I[i]) for i,j in [(0,1),(0,2),(1,2)]])
P=I[0:1].T@I[:1]
u,wt=np.polynomial.legendre.leggauss(20)
u=(u+1)/2;wt=wt*u*u/2
def k(x,z):return 2*(ff(x*x+z*z)-ff(x*x)-ff(z*z))
def herm(v):return .5*(v+v.swapaxes(-1,-2))
def spectral(a,b,model):
    avg=(a[:,None]+a)/2.
    if model=='log':return mean(a,a)
    if model=='harm':return avg*(1.-((a[:,None]-a)/(2*avg))**2/3.)
    if model=='simpson':return (2*avg+np.sqrt(a[:,None]*a))/3
    if model=='wy':return .5*(avg+np.sqrt(a[:,None]*a))
    raise KeyError(model)

def gram(B,x,z,mode):
    model,strength=mode.split('/')
    a,U=np.linalg.eigh(B)
    a=a.clip(2.e-10)
    L=spectral(a,U,model)
    avg=(a[:,None]+a)/2.
    p=np.array([B[0,0],1.-B[0,0]])
    d=x[0]-x[1]
    K=np.concatenate([(p[0]*P)[None],bases])
    St=(U.T@K@U).reshape(5,9)
    met=(St/L.ravel())@St.T
    E=(R.T@K@R).diagonal(axis1=1,axis2=2)
    loss=met-(E/np.diag(R.T@B@R))@E.T
    roots=z/(1.-np.outer(u*u,x*x))
    M=roots.T@(wt[:,None]*roots)
    H=K*d
    H[0]+=x[1]*B
    A=.5*H
    Q=-.5*H
    A[0]+=B/2;Q[0]+=B/2
    j=J.T
    # Odd matrix W = P Diag[(1-x)a] - Diag[(1+x)a] T_
    W=(A[None]*((1.-x)[:,None]*j)[:,None,None,:]-
       ((1.+x)[:,None]*j)[:,None,:,None]*Q[None])/d
    W=U.T@W@U
    def qf(X):
        b=(M@X.reshape(2,-1)).reshape(2,5,9)/avg.ravel()
        return X[0].reshape(5,9)@b[0].T+X[1].reshape(5,9)@b[1].T
    s=qf(herm(W));g=qf(W)*.5
    def opt(q):
        l=loss+q
        y=np.r_[1.,-np.linalg.solve(l[1:,1:],l[1:,0])]
        return y@l@y,y
    if strength=='max':
        alpha=0.;l0,y=opt(s)
        if y@(g-s)@y>0.:
            alpha=1.;lg,h=opt(g)
            if h@(g-s)@h<0.:
                a0=0.;b0=1.
                for _ in range(16):
                    alpha=.5*(a0+b0)
                    l,h=opt(s+alpha*(g-s))
                    if h@(g-s)@h<0.:b0=alpha
                    else:a0=alpha
    else:alpha=float(strength)
    l,y=opt(s+alpha*(g-s))
    loss=y@loss@y;cv=l-loss
    H=(H.reshape(5,9).T@y).reshape(3,3)
    return loss,cv,alpha,H

def target(v,mode,eps,detail=False):
    W=v[:9].reshape(3,3)
    Q=W.T@W+np.eye(3)*1.e-8; B=Q/Q.trace()
    p=np.array([B[0,0],1-B[0,0]])
    A=v[9:].reshape(2,2)
    x,z=(A/np.sqrt(1.+(A*A).sum(0)))
    d=x[0]-x[1]
    if abs(d)<1.e-7: x[0]+=1.e-7-d;d=1.e-7
    L,O,alpha,H=gram(B,x,z,mode)
    k0=k(p@x,p@z)-p@k(x,z)
    if abs(d)<1.e-4:k0=min(k0,0.)
    e=k0/(d*d*p.prod())
    pay=d*d*(L+O)
    if detail:
        a,b=np.linalg.eigvalsh(np.array([B+H,B-H]))
        return dict(B=B.tolist(),H=H.tolist(),p=p.tolist(),x=x.tolist(),z=z.tolist(),
                  L=L,O=O,e=e,alpha=alpha,den=k0,score=pay-k0,ratio=(pay/k0 if k0>1.e-10 else None),
                  spec=[a.tolist(),b.tolist()],q=(R.T@B@R).diagonal().tolist())
    if eps<0:return pay+eps*k0
    if eps==0:return pay-k0
    return 2*(pay+eps*10)/(k0+np.hypot(k0,eps))

def start(rng,k):
    w=rng.normal(size=(3,3))
    if k%3<2:
        w*=.08
        w[0,2]+=rng.uniform(.6,1.2)
        u=.5**rng.uniform(0.,3.)
        w[1,0]+=u
        w[2,1]+=u
    x=rng.uniform(-.1,.8,2)
    z=rng.uniform(.15,1.2,2)
    if k%2:
        z=1-x
    return np.r_[w.flatten(),x,z]
def probe(job):
    k,mode=job
    rng=np.random.default_rng(k)
    v=start(rng,k)
    rows=[]
    for eps in [-5.,1.e-5,1.e-7,0.]:
        f=lambda t:target(t,mode,eps)
        t=minimize(f,v,method='L-BFGS-B',options=dict(ftol=4.e-11,gtol=1.e-7,maxiter=90))
        v=t.x
        rec=target(v,mode,0,True)
        rows.append(dict(k=k,mode=mode,eps=eps,v=v.tolist(),**rec))
        if rec['den']<1.e-9 and eps<0:break
    return rows
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=12)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--modes',nargs='+',default=['log/0','log/max','simpson/max','wy/max'])
    p.add_argument('--out',default='results/binary-odd.jsonl')
    g=p.parse_args()
    with ProcessPoolExecutor(g.workers) as pool,open(g.out,'w') as f:
        for mode in g.modes:
            rows=[]
            for vals in pool.map(probe,[(45671+k,mode) for k in range(g.starts)]):
                for row in vals:
                    rows.append(row);print(json.dumps(row),file=f,flush=True)
            print(mode,len(rows),'low score',min(row['score'] for row in rows),flush=True)
            vals=[r for r in rows if r['ratio'] is not None]
            if vals:
                print({k:t for k,t in min(vals,key=lambda r:r['ratio']).items() if k not in ['v','H','B']},flush=True)
