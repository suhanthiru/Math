"""Stress the single crossed condition by targeting a negative conditional cost."""
from coherence_relax import *

def special(n,c,seedno):
    rng=np.random.default_rng(seedno)
    R=Rm(n,c)
    if n<=3:
        q=ket(n);r=R[:,0]
        v=unit(r-q*np.vdot(q,r))
        if n==3:
            M=np.stack([q,v,unit(np.cross(q,v))],axis=1)
        else:
            M=np.stack([q,v],axis=1)
    else:
        # two disjoint coset rays for the cyclic Fourier matrix of order four
        M=np.array([[1,0,1,0],[0,1,0,1],[1,0,-1,0],[0,-1,0,1]],complex)/np.sqrt(2.)
    x,z=rng.uniform(.15,.48,2)
    v=rng.uniform(.01,.28)
    w=rng.uniform(.03,.97)
    if n==4:
        beta=np.diag([.498,.498,.002,.002])
        H=np.diag([x-v,x+v,x,x])
        H[0,0]=x-v;H[1,1]=x+v
        H=M@H@adj(M)
    else:
        beta=np.eye(n)/2
        if n==3:
            beta[0,0]=beta[1,1]=w/2;beta[2,2]=1-w
        H=x*np.eye(n)+v*(2*proj(r)-np.eye(n))
    D=M@np.sqrt(beta)@adj(M)
    y=np.zeros((2,n,n+1),complex)
    for i,s in enumerate([1,-1]):
        vals,U=np.linalg.eigh((np.eye(n)+s*H)/2.)
        y[i,:,:n]=D@((U*np.sqrt(vals))@adj(U))+.003*random_vec(rng,(n,n))
    p,t=(y[:,:,:n]@adj(y[:,:,:n])).diagonal(axis1=1,axis2=2).real
    xs=(p-t)/(p+t)
    zs=(z-(xs-x)*.93).clip(.015,.78)
    y[:,:,n]=.5*zs/np.sqrt(np.maximum(1-xs**2-zs**2,.03))
    return pack(y)

def calc(job):
    n,c,k=job; R=Rm(n,c)
    x=seed(n,R,k) if k%3==0 else special(n,c,k)
    rec=[]
    for w,floor in [(7.,0.),(1.,.000002),(1.,.000000008),(1.,0.)]:
        def fn(y):return obj(y,n,R,'metric',False,False,w,floor)
        o=minimize(fn,x,jac=True,method='L-BFGS-B',options=dict(ftol=8.e-14,gtol=3.e-9,
                    maxiter=160,maxcor=30,maxls=30))
        if np.isfinite(o.fun):x=o.x
        g=obj(x,n,R,'metric',False,True)
        rec.append(dict(k=k,n=n,c=c,floor=floor,weight=w,objective=o.fun,
                   ratio=-(g['loss']+g['residual'])/g['cost'] if g['cost']<-1.e-9 else None,**g))
        if g['cost']>-1.e-9 and floor==0:break
    return rec

if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',type=int,default=40)
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--out',default='results/coherence-ratios.jsonl')
    args=ps.parse_args();check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for n,c in [(3,0.),(2,-1/3),(4,0.),(2,-.5)]:
            allrows=[]
            for rows in pool.map(calc,[(n,c,29133+i) for i in range(args.starts)]):
                for r in rows:
                    allrows.append(r);print(json.dumps(r),file=f,flush=True)
            candidates=[g for g in allrows if g['ratio'] is not None]
            print(n,c,len(candidates),min(g['score'] for g in allrows),flush=True)
            if candidates:print({k:v for k,v in min(candidates,key=lambda g:g['ratio']).items() if k!='v'},flush=True)
