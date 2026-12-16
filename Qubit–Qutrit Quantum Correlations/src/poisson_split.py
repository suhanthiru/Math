"""Three-factor trace bounds with all placements of the coupled logarithm.
Only the actual normalized exponential criterion is equivalent to CQC.
All costs use natural logarithms and the chart from dual_rate.py.
"""
from dual_rate import *
from outer_root import norm4

def root(H):
    d,U=np.linalg.eigh(H)
    v=np.exp(d/2)
    x=(d[:,None]-d)*.25
    # non-singular divided difference, including repeated eigenvalues
    K=np.divide(v[:,None]-v,4*x,out=(v[:,None]+v)/4,where=abs(x)>1.e-7)
    return (U*v)@adj(U),lambda G:U@(K*(adj(U)@G@U))@adj(U)
def poisson(HA,HB,HC,rot=True,Q=None):
    A,da=root(HA);B,db=root(HB)
    if Q is None:l,V=np.linalg.eigh(HC)
    else:l,V=(adj(Q)@HC@Q).diagonal().real,Q
    C=adj(V)@A@V
    D=adj(V)@B@V
    t,g,h,q=norm4(C,D,l/4,rot)
    sk=(g@C-C@g)+(h@D-D@h)
    d=l[:,None]-l
    k=np.divide(sk,d,out=np.zeros_like(sk),where=abs(d)>2.e-8)
    k=(k+adj(k))/2+np.diag(q/4)
    return t,da(V@g@adj(V)),db(V@h@adj(V)),V@k@adj(V)
def triple(u,n,c,mode,rot=True,detail=False):
    l=3+n*n-1
    P,_=traceless(2);R,T=traceless(n)
    A=np.einsum('i,ijk->jk',u[:3],P)
    B=np.einsum('i,ijk->jk',u[3:l],R)
    a,b0,da=gibbs(A)
    b,b1,db=gibbs(B)
    HA=np.kron(A-b0*I2,np.eye(n))
    HB=np.kron(I2,B-b1*np.eye(n))
    items=[]
    H=[]
    for (W,J,Q),e in zip(choices(n,c),u[l:].reshape(2,n-1)):
        p=(adj(J)@b@J).diagonal().real
        q=(adj(W)@a@W)[0,0].real.clip(1.e-14,1-1.e-14)
        v,pull=rows(q,p,e@T)
        H.append((Q*v.ravel())@adj(Q))
        items.append((W,J,Q,pull))
    # Merged part has Alice's logarithm and Q likelihood.
    if mode=='V':
        t,g,h,k=poisson(HA+H[0],HB,H[1],rot,items[1][2])
        gs=[g,k]
    elif mode=='B':
        t,g,k,h=poisson(HA+H[0],H[1],HB,rot,np.kron(I2,np.linalg.eigh(B)[1]))
        gs=[g,k]
    elif mode=='AU':
        t,h,k,g=poisson(HB,H[1],HA+H[0],rot)
        gs=[g,k]
    elif mode=='AB':
        t,k1,k2,g=poisson(H[0],H[1],HA+HB,rot,np.kron(np.linalg.eigh(A)[1],np.linalg.eigh(B)[1]))
        h=g
        gs=[k1,k2]
    elif mode=='UV':
        t,g,h,k=poisson(HA,HB,H[0]+H[1],rot)
        gs=[k,k]
    elif mode=='AB-U-V':
        K,dK=root(HA+HB)
        L,dL=root(H[0]+H[1])
        t=np.trace(K@L@K@L).real
        g=h=2*dK(L@K@L)
        gs=[2*dL(K@L@K)]*2
    elif mode=='AUV-B':
        K,dK=root(HB)
        L,dL=root(HA+H[0]+H[1])
        t=np.trace(K@L@K@L).real
        h=2*dK(L@K@L)
        g=2*dL(K@L@K)
        gs=[g,g]
    elif mode=='AU-BV':
        K,dK=root(HA+H[0])
        L,dL=root(HB+H[1])
        t=np.trace(K@L@K@L).real
        g=2*dK(L@K@L)
        h=2*dL(K@L@K)
        gs=[g,h]
    else:raise ValueError(mode)
    G=reduce(g)[0]-np.trace(g).real*a
    M=reduce(h)[1]-np.trace(h).real*b
    D=np.zeros_like(a);E=np.zeros_like(b);L=[]
    for (W,J,Q,pull),W1 in zip(items,gs):
        Z1=(adj(Q)@W1@Q).diagonal().real.copy()
        r,j,k=pull(Z1.reshape(2,n))
        D+=r*proj(W[:,0]);E+=(J*j)@adj(J);L.extend(T@k)
    grad=np.r_[np.einsum('ijk,kj->i',P,G+da(D)).real,
        np.einsum('ijk,kj->i',R,M+db(E)).real,L]
    if detail:
        m=chart(u,n,c,full=True)
        z=info(m['rho'],bases=[(W,J) for W,J,Q in choices(n,c)])
        return dict(surplus=t-1.,log_trace=m['F'],**z)
    return 1.-t,-grad

def tests(modes):
    rng=np.random.default_rng(30987)
    for n,c in [(3,0.),(2,-1/3),(4,0.)]:
        for _ in range(4):
            x,d=rng.normal(size=(2,n*n+2*n))
            for mode in modes:
                f=lambda v:triple(v,n,c,mode)
                h=1.e-5
                delta=(f(x+d*h)[0]-f(x-d*h)[0])/(2*h)
                q=f(x)[1]@d
                if abs(delta-q)>8.e-7:raise ValueError(('gradient',n,mode,delta,q))
                t=triple(x,n,c,mode,True,True)
                if t['surplus']+1.e-10<np.expm1(t['log_trace']):raise ValueError(('SBT',mode,t))
    print('finite-difference and trace tests passed',flush=True)
def initial(n,c,seed):
    rng=np.random.default_rng(seed)
    x=rng.normal(size=n*n+2*n)
    x[:3]*=[.5,.5,.03]
    k=n*n+2
    x[k:]*=rng.choice([.05,.5,1.6])
    if n==3 and seed%4!=0:
        w=unit([0.,1.,-1.])
        x[3:k]=(-1 if seed%4==1 else 1)*rng.uniform(2.,10.)*np.einsum('ijk,kj->i',traceless(n)[0],proj(w)).real
        x[3:k]+=.03*rng.normal(size=k-3)
        if seed%4==2:
            x[k:]=np.outer(rng.uniform(-1.6,1.6,2),traceless(n)[1][:,0]).ravel()
    if n==2 and seed%2==1:x[3:k]*=[.05,.33,.001]
    if n==4 and seed%2==0:
        v=unit([1.,0.,1.,0.]);w=unit([0.,1.,0.,-1.])
        x[3:k]=6*np.einsum('ijk,kj->i',traceless(n)[0],proj(v)+proj(w)).real
    return x
def work(job):
    n,c,mode,seed,rot=job
    x=initial(n,c,seed)
    k=n*n+2
    sol=minimize(triple,x,args=(n,c,mode,rot),jac=True,method='L-BFGS-B',
            bounds=[(-4.,4.)]*3+[(-12.,12.)]*(k-3)+[(-9.,9.)]*(2*n-2),
            options=dict(gtol=1.e-9,ftol=2.e-14,maxiter=270,maxcor=24))
    rec=triple(sol.x,n,c,mode,rot,True)
    return dict(seed=seed,n=n,c=c,mode=mode,rot=rot,u=sol.x.tolist(),iterations=sol.nit,**rec)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=24)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--out',default='results/poisson-split.jsonl')
    p.add_argument('--raw',action='store_true')
    p.add_argument('--sizes',nargs='+',type=int,default=[3,4])
    p.add_argument('--modes',nargs='+',default=['V','B','AU','AB','UV','AUV-B','AU-BV','AB-U-V'])
    a=p.parse_args();tests(a.modes)
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for n in a.sizes:
            for mode in a.modes:
                d=list(pool.map(work,[(n,-1/3 if n==2 else 0.,mode,47137+k,not a.raw) for k in range(a.starts)]))
                for r in d:print(json.dumps(r),file=f,flush=True)
                best=max(d,key=lambda y:y['surplus'])
                print(n,mode,sum(g['surplus']>1.e-8 for g in d),sum(g['log_trace']>1.e-8 for g in d),
                      {i:best[i] for i in ('seed','surplus','log_trace','gap')},flush=True)
