"""Does pinching to at least one of the nine binary problems improve the gap?
This is only a test of a possible reduction, with analytic gradients.
"""
from cqc import *
from coherence_relax import adj
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
import argparse,json

def parity():
    M=[]
    for q in range(3):
        for r in range(3):
            D=fourier(3)[:,r]*np.sqrt(3.)
            T=np.eye(3)[(2*q-np.arange(3))%3,:]
            M.append(np.kron(I2,(D[:,None]*T)*D.conj()))
    return np.array(M)
U=parity()

def logmany(t):
    a,b=np.linalg.eigh(t)
    return (b*np.log(a.clip(1.e-25))[:,None,:])@adj(b)
def gs(y):
    F=basis(2,3)
    YY=np.concatenate([y[None,:,:],.5*(y+U@y@U)])
    b=YY[:,:3,:3]+YY[:,3:,3:]
    l=logmany(b)
    H=logmany(YY)
    H[:,:3,:3]-=l;H[:,3:,3:]-=l
    for q in [np.eye(6),F]:
        p=(adj(q)@YY@q).diagonal(axis1=1,axis2=2).real.reshape(-1,2,3)
        d=np.log(p.clip(1.e-25))-np.log(p.sum(1,keepdims=True).clip(1.e-25))
        H-=(q*d.reshape(-1,1,6))@adj(q)
    gap=(H.conj()*YY).sum((1,2)).real
    dg=H[0]-.5*(H[1:]+U@H[1:]@U)
    return gap[0]-gap[1:],dg
def score(x,t):
    W=unpack(x,6)
    y=gram(W)
    z,d=gs(y)
    if t:
        u=np.exp(t*(z-z.max()))
        v=z.max()+np.log(u.mean())/t
        g=np.einsum('i,ijk->jk',u/u.sum(),d)
    else:v=z.mean();g=d.mean(0)
    return v,pack(2*((g-np.eye(6)*np.vdot(g,y).real)@W)/np.vdot(W,W).real)

def run(j):
    k,typ=j
    rng=np.random.default_rng(k)
    W=random_vec(rng,(6,6))
    if k%3==0:
        W+=7*np.eye(6)+np.kron(X+Z,np.eye(3))*2
    if k%3==2:
        # A perturbation of a fair equality.
        a=rng.uniform(-.8,.8,3)
        a[k%2]=a[2]
        B=np.diag(rng.uniform(.1,1.,3)).astype(complex)
        B[k%2,2]=rng.uniform(.25,.7)+.2j
        W=.04*W+np.vstack([np.hstack([np.sqrt(1+a)[:,None]*B,np.zeros((3,3))]),
                       np.hstack([np.zeros((3,3)),np.sqrt(1-a)[:,None]*B])])
    x=pack(W/np.linalg.norm(W))
    for t in ([0.] if typ=='avg' else [80.,3.e3,2.e5,1.e8]):
        o=minimize(score,x,args=(t,),jac=True,method='L-BFGS-B',
                options=dict(ftol=3.e-14,maxiter=150,gtol=1.e-9,maxcor=28))
        x=o.x/np.linalg.norm(o.x)
    y=gram(unpack(x,6))
    v,d=gs(y)
    return dict(k=k,typ=typ,rho=save_matrix(y),remainder=v.tolist(),
             avg=v.mean(),peak=v.max(),**info(y))

def check():
    rng=np.random.default_rng(7991)
    for j in range(4):
        x,d=rng.normal(size=(2,72))
        y=gram(unpack(x,6))
        v,h=gs(y)
        for i,u in enumerate(U):
            assert abs(v[i]-(info(y)['gap']-info(.5*(y+u@y@u))['gap']))<1.e-12
        for t in [0.,101.]:
            fp=lambda a:score(x+a*d,t)[0]
            assert abs((fp(1.e-6)-fp(-1.e-6))/2.e-6-score(x,t)[1]@d)<2.e-7

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--starts',type=int,default=24)
    p.add_argument('--workers',type=int,default=4)
    args=p.parse_args();check()
    with open('results/parity.jsonl','w') as f,ProcessPoolExecutor(args.workers) as pool:
        for typ in ('avg','peak'):
            vs=list(pool.map(run,[(24134+j,typ) for j in range(args.starts)]))
            for v in vs:print(json.dumps(v),file=f,flush=True)
            print(typ,sum(v[typ]<-1.e-8 for v in vs),{k:v for k,v in min(vs,key=lambda t:t[typ]).items() if k!='rho'},flush=True)
