"""Pinching in a fixed basis. Compare the relative entropy loss with
the squared norm in the ordinary Petz estimate. Probe for a coefficient
stronger than the spectral proof in the manuscript. Numerical only.
"""
from geometric import *
def base(P,Q):
    p=P.diagonal().real;q=Q.diagonal().real
    x,A=eig(P);y,B=eig(Q)
    S=sqmat(x,A);T0=sqmat(y,B)
    Z=np.sqrt(p/q)
    g=(A*np.log(x))@adj(A)-(B*np.log(y))@adj(B)-np.diag(np.log(p/q))
    h=np.diag(p/q)-B@((adj(B)@P@B)/mean(y,y))@adj(B)
    loss=np.vdot(P,g).real
    d=(S@T0).diagonal().real*Z
    diff=S-Z[:,None]*T0
    cost=np.vdot(diff,diff).real
    gp=np.diag(2-d/p)-rootder(x,A,Z[:,None]*T0+T0*Z)
    gq=np.diag(d/q)-rootder(y,B,Z[:,None]*S+S*Z)
    return loss,cost,np.stack([g,h]),np.stack([gp,gq])
def objp(v,n,eps,delta,details=False):
    R=unpack(v,2*n).reshape(2,n,n)
    M=R@adj(R)+eps*np.eye(n)
    scale=M.trace(axis1=1,axis2=2).real[:,None,None]
    M=M/scale
    loss,cost,g,h=base(*M)
    r=(loss+delta)/(cost+delta*.0001)
    if details:
        return dict(v=v.tolist(),loss=loss,cost=cost,ratio=loss/max(1.e-26,cost),
                    p=np.linalg.eigvalsh(M[0]).tolist(),q=np.linalg.eigvalsh(M[1]).tolist())
    y=(g-r*h)/(cost+delta*.0001)
    m=np.einsum('aij,aji->a',M,y).real[:,None,None]
    return r,pack(2*(y-m*np.eye(n))@R/scale)

def run(job):
    n,k=job;rng=np.random.default_rng(k)
    if k%4==0:
        R=rng.normal(size=4*n*n)
    else:
        W=random_vec(rng,(n,n))
        W=W*np.exp(-np.linspace(0,rng.uniform(.5,8),n))
        P=W+rng.uniform(.04,.8)*random_vec(rng,(n,n))*abs(W)
        if k%4==2:P[:,n//2:]*=.0001
        if k%4==3:P*=np.exp(rng.normal(size=(n,1))*2)
        R=pack(np.stack([P,W]))
    v=R;rec=[]
    for eps,delta in [(1.e-10,1.e-4),(1.e-13,1.e-9)]:
        args=(n,eps,delta)
        g=minimize(objp,v,args=args,method='L-BFGS-B',jac=True,
             options=dict(maxiter=330,maxcor=25,gtol=1.e-10,ftol=5.e-14,maxls=50))
        v=g.x
        rec.append(dict(k=k,n=n,eps=eps,delta=delta,**objp(v,*args,True)))
    return rec

if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',type=int,default=36)
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--out',default='results/hellinger.jsonl')
    args=ps.parse_args()
    rng=np.random.default_rng(77113)
    for _ in range(8):
        x,u=rng.normal(size=(2,36))
        h=1.e-5
        fn=lambda v:objp(v,3,1.e-10,1.e-6)
        if abs((fn(x+h*u)[0]-fn(x-h*u)[0])/(2*h)-fn(x)[1]@u)>1.e-6:raise ValueError('gradient')
    print('gradients passed')
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for n in [2,3,4,6]:
            data=[]
            for a in pool.map(run,[(n,i+41002) for i in range(args.starts)]):
                for row in a:
                    print(json.dumps(row),file=f,flush=True)
                    data.append(row)
            for delta in [1.e-4,1.e-9]:
                g=min((z for z in data if z['delta']==delta),key=lambda r:r['ratio'])
                print({k:v for k,v in g.items() if k!='v'},flush=True)
