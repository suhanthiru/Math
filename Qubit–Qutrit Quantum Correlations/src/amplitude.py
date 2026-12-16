"""Explore a lower bound for binary data processing through square roots.
All results here concern auxiliary inequalities only.
"""
from geometric import *

def amplitude(P,Q,R):
    p=red(P,R);q=red(Q,R)
    f=(p-q)/(p+q)
    g=2*np.sqrt(p*q)/(p+q)
    a,U=eig(P);b,V=eig(Q)
    S=sqmat(a,U);Z=sqmat(b,V)
    N=red(S@Z,R)
    t=g@((p+q)*g-2*N)
    D=(R*g)@adj(R)
    dP=(R*((1-f)**2+f*g*N/p))@adj(R)-rootder(a,U,D@Z+Z@D)
    dQ=(R*((1+f)**2-f*g*N/q))@adj(R)-rootder(b,V,D@S+S@D)
    return t,dP,dQ

def objective(v,n,loss,ratio=False,target=1.,full=False):
    W=unpack(v,2*n).reshape(2,n,n)
    P0=W@adj(W)
    eps=1.e-11
    sc=np.vdot(W,W).real+2*n*eps
    P,Q=(P0+np.eye(n)*eps)/sc
    I=np.eye(n)
    x,u,w=met(P,Q,I,loss)
    y,a,b=amplitude(P,Q,I)
    if full:return dict(v=v.tolist(),x=x,y=y,ratio=x/max(1.e-15,y))
    if ratio:
        val=(x+1.e-8)/(y+1.e-10)
        grad=np.stack([u-val*a,w-val*b])/(y+1.e-10)
    else:
        val=x-target*y
        grad=np.stack([u-target*a,w-target*b])
    return val,pack(2*(grad-np.vdot(grad,np.stack([P,Q])).real*np.eye(n))@W/sc)
def search(job):
    n,loss,k=job
    rng=np.random.default_rng(k)
    v=rng.normal(size=4*n*n)
    if k%4==1:
        v[:2*n*n]*=6.
        v[2*n*n:]*=.001
    if k%4==2:
        V=unpack(v,2*n).reshape(2,n,n)
        V[0]+=1.5*V[1]
        V[:,:,1:]*=.1
        v=pack(V)
    opt={'ftol':2.e-13,'gtol':2.e-9,'maxiter':250,'maxcor':25}
    g=minimize(objective,v,args=(n,loss,True),method='L-BFGS-B',jac=True,options=opt)
    m=objective(g.x,n,loss,full=True)
    return dict(n=n,loss=loss,k=k,steps=g.nit,**m)
def check():
    rng=np.random.default_rng(77113)
    for _ in range(6):
        x,u=rng.normal(size=(2,36))
        h=1.e-5
        for loss in ('exact','metric'):
            fn=lambda v:objective(v,3,loss)
            if abs((fn(x+h*u)[0]-fn(x-h*u)[0])/(2*h)-fn(x)[1]@u)>1.e-6:raise ValueError('gradient')
    print('gradients passed')
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',type=int,default=32)
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--out',default='results/amplitude.jsonl')
    args=ps.parse_args();check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for n in [2,3,4]:
            for loss in ('exact','metric'):
                m=list(pool.map(search,[(n,loss,i+39620) for i in range(args.starts)]))
                for row in m:print(json.dumps(row),file=f,flush=True)
                g=min(m,key=lambda r:r['ratio'])
                print({k:v for k,v in g.items() if k!='v'},flush=True)
