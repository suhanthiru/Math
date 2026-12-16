"""Look for an obstruction to simultaneously using the nine parity
pinchings and the two crossed estimates. All cutoffs affect search only.
"""
from parity import *
from controls import crossed,onplane
def refH(x):
    a,b=reduce(x)
    m=logmany(np.array([x]))[0]
    g=m-np.kron(logmany(a[None])[0],np.eye(3))-np.kron(I2,logmany(b[None])[0])
    for q in (np.eye(6),basis(2,3)):
        p=(adj(q)@x@q).diagonal().real.reshape(2,3)
        d=np.log(p.clip(1.e-25))-np.log(p.sum(0,keepdims=True).clip(1.e-25))-np.log(p.sum(1,keepdims=True).clip(1.e-25))
        g-=(q*d.flatten())@adj(q)
    return m,g
J=np.stack([np.kron(fourier(2),np.eye(3)),np.kron(I2,fourier(3))])
rows=np.arange(6)//3;cols=np.arange(6)%3
mask=np.array([rows[:,None]==rows,cols[:,None]==cols])
def tests(y,fac=1.):
    v,d=gs(y)
    m,g=refH(y)
    p=adj(J)@y@J
    u=(mask[:,None]*p[None]).reshape(4,6,6)
    h=logmany(u).reshape(2,2,6,6).sum(0)
    h-=np.eye(6)*np.log(p.diagonal(axis1=1,axis2=2).real.clip(1.e-25))[:,None]
    B=g-m+J@h@adj(J)
    E=np.einsum('ji,tij->t',y,B).real
    return np.r_[v,fac*E],np.concatenate([d,fac*B])

def fn(x,t,fac):
    W=unpack(x,6)
    y=gram(W)
    z,d=tests(y,fac)
    u=np.exp(t*(z-z.max()))
    v=z.max()+np.log(u.mean())/t
    g=np.einsum('i,ijk->jk',u/u.sum(),d)
    return v,pack(2*((g-np.eye(6)*np.vdot(g,y).real)@W)/np.vdot(W,W).real)
def check():
    rng=np.random.default_rng(13639)
    for _ in range(8):
        x,d=rng.normal(size=(2,72))
        y=gram(unpack(x,6))
        z,g=tests(y);w=crossed(y)
        if max(abs(z[-2:]-[w['crossed1'],w['crossed2']]))>1.e-10:raise ArithmeticError('crossed')
        t=160.
        fp=lambda a:fn(x+a*d,t,1.23)[0]
        if abs((fp(1.e-6)-fp(-1.e-6))/2.e-6-fn(x,t,1.23)[1]@d)>2.e-7:raise ArithmeticError('slope')
    print('gradient and crossed checks passed',flush=True)

def run(job):
    k,fac=job
    rng=np.random.default_rng(k)
    W=random_vec(rng,(6,6))
    if k%4 in (0,1,3):
        a=rng.uniform(.05,.4)
        v=onplane(a,rng.uniform(.03,.48*(1-np.sqrt(2)*a)))
        if k%4==1:
            wa=unit([0.,1.,-1.])
            v=v+rng.uniform(.08,1.8)*np.kron(bloch(a,0.,a),proj(wa))
        h,b=np.linalg.eigh(v)
        W=10.**rng.uniform(-3.,-1.)*W+(b*np.sqrt(h.clip(0.)))@adj(b)
    x=pack(W/np.linalg.norm(W))
    for t in ([150.,2.e3,2.e5,2.e7,1.e9] if k%3 else [2.e5,2.e7,1.e9]):
        o=minimize(fn,x,args=(t,fac),jac=True,method='L-BFGS-B',
            options=dict(ftol=1.e-15,maxiter=150,gtol=1.e-10,maxcor=28))
        x=o.x/np.linalg.norm(o.x)
    y=gram(unpack(x,6));v,d=tests(y,fac)
    return dict(k=k,fac=fac,rho=save_matrix(y),remainder=v[:9].tolist(),
             peak=v.max(),**crossed(y))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--starts',type=int,default=20)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--out',default='results/parity-cross.jsonl')
    a=p.parse_args();check()
    with open(a.out,'w') as f,ProcessPoolExecutor(a.workers) as pool:
        for fac in (1.,10.,.1):
            vs=list(pool.map(run,[(64134+j,fac) for j in range(a.starts)]))
            for v in vs:print(json.dumps(v),file=f,flush=True)
            print(fac,sum(v['peak']<-1.e-8 for v in vs),{k:v for k,v in min(vs,key=lambda t:t['peak']).items() if k!='rho'},flush=True)
