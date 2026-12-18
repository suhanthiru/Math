"""Test a quadratic relaxation of the crossed inequality on Hermitian
amplitudes of arbitrary sign, optionally with an auxiliary multiplicity.
This is not a search on physical states. The modes 'avg' and 'geo'
are exploratory approximations to the interpolated amplitude.
"""
from coherence_relax import *
from geometric import Td
from coherence_ratios import special
from itertools import product

def root_penalty(W,mode):
    # pair, channel, row and column
    a=(abs(W)**2).sum((1,3)).clip(1.e-26)
    d=a/a.sum(0)
    q=np.log(d)
    s=(q[:,:,None]-q[:,None,:])/4.
    k=np.exp((q[:,:,None]+q[:,None,:])/4.)
    if mode=='sbt':
        k*=np.divide(s,np.sinh(s),out=1-s*s/6,where=abs(s)>1.e-6)
        f=1+np.divide(1.,s,out=np.zeros_like(s),where=abs(s)>1.e-5)-np.divide(
           1.,np.tanh(s),out=s/3,where=abs(s)>1.e-5)
    elif mode=='geo':f=1.
    elif mode=='avg':
        z=np.sqrt(d)
        f=2*z[:,:,None]/(z[:,:,None]+z[:,None,:])
        k=.5*(z[:,:,None]+z[:,None,:])
    elif mode.startswith('row'):
        # Sum of squared orthogonal projections in the R rows
        z=np.sqrt(d)[:,None,:,None]
        V=(z*W).sum(0)
        G=-2*V*z
        dq=.5*((G.conj()*W).real).sum((1,3))
        G+=((dq-d*dq.sum(0))/a)[:,None,:,None]*2*W
        factor=float(mode[3:])
        return factor*(1.-np.vdot(V,V).real),factor*.5*(G+adj(G))
    else:raise ValueError(mode)
    V=(k[:,None]*W).sum(0)
    G=-2*V*k[:,None]
    dq=.5*((G.conj()*W).real.sum(1)*f).sum(2)
    G+=((dq-d*dq.sum(0))/a)[:,None,:,None]*2*W
    return 1.-np.vdot(V,V).real,.5*(G+adj(G))

def cost(v,n,R,mode,detail=False,weight=1.,floor=0.,geo=2/np.pi):
    restriction,method,mode=mode.split('/')
    scale_z=float(restriction)
    # smooth exterior penalty on the absolute mean. For mode 9 the
    # angular criterion from the qubit lift replaces a fixed ceiling.
    Z=unpack(v[:2*n],1).ravel()
    U=unpack(v[2*n:],2*n).reshape(2,-1,n,n)
    U=.5*(U+adj(U))
    norm=np.linalg.norm(U)
    W=U/norm
    a=(abs(W)**2).sum((1,3)).clip(1.e-23)
    p=a.sum(0)
    x=((a[0]-a[1])/p).clip(-1.+1.e-13,1.-1.e-13)
    w=1+abs(Z)**2
    g=np.sqrt(1-x*x)
    z=Z*g/np.sqrt(w)
    x0=x@p;z0=z@p
    if method=='full':
        phi,dx,dz=km(x,z,0.)
        m,u0,v0=km(x0,z0,0.)
    else:
        from basic_root import phi0
        phi,dx,dz=phi0(x,z,int(method))
        m,u0,v0=phi0(x0,z0,int(method))
    E=p@phi-m
    L,G=root_penalty(adj(R)@W@R,mode)
    factor=2. if method=='full' else 3.
    L*=factor;G=factor*(R@G@adj(R))
    tau=T(x*x) if method=='full' else np.ones_like(x)
    if method!='full':geo=1.
    d=tau*z
    P,Q=W
    M=np.diag(p*g)-2*(P*Q.conj()).sum(0)
    y=M@d
    cv=geo*np.vdot(d,y).real
    if scale_z==9:
        # T(x^2+|z|^2) < A(|x|, |z_obs|) <= 1/(1-x^2)
        # and |z_obs| <= |x|. This necessary relaxation works at every radius.
        s=x0*x0+abs(z0)**2
        tg=T(s)
        dts=(1/(1-s)-tg)/(2*s) if s>1e-6 else 1/3+2*s/5
        if tg>1.6: # avoid large near-edge derivatives, use reciprocal
            rpen=max(0.,1.-x0*x0-1./tg)
            dxp,dzp=2*x0*(dts/tg**2-1.),2*z0*dts/tg**2
        else:
            rpen=max(0.,1.-x0*x0-1./tg)
            dxp,dzp=2*x0*(dts/tg**2-1.),2*z0*dts/tg**2
    else:
        rpen=max(0.,abs(z0)-scale_z*abs(x0))
        dxp,dzp=-scale_z*np.sign(x0),z0/max(abs(z0),1.e-20)
    pay=12.*rpen*rpen
    score=L+E+cv+pay
    if detail:
        a=(abs(adj(R)@W@R)**2).sum((1,3))
        return dict(estimate=score-pay,penalty=pay,cost=E,loss=L,residual=cv,ratio=None if E>=-1.e-9 else -(cv+L+pay)/E,
                    x=x.tolist(),p=p.tolist(),z=z.real.tolist(),im=z.imag.tolist(),q=a.sum(0).tolist(),
                    f=((a[0]-a[1])/a.sum(0)).tolist(),x0=x0,z0=abs(z0),spec=np.linalg.eigvalsh(W).tolist())
    scale=1.
    if floor:
        den=np.hypot(E,floor)
        numer=L+cv+pay+10*floor
        scale=2./(den-E)
        score=numer*scale
        weight=numer/den
    else:score+=(weight-1.)*E
    G[0]-=2*geo*d[:,None]*Q*d.conj()
    G[1]-=2*geo*d.conj()[:,None]*P*d
    dp=24*rpen*(dxp*x+(dzp.conjugate()*z).real)+weight*(phi-u0*x-(v0.conjugate()*z).real)+geo*g*abs(d)**2
    dz=p*(weight*(dz-v0)+24*rpen*dzp)+2*geo*tau*y
    dx=p*(weight*(dx-u0)+24*rpen*dxp)-(dz.conj()*z).real*x/(1-x*x)+geo*(-p*x/g*abs(d)**2+2*Td(x)*(y.conj()*z).real*(method=='full'))
    dr=g/np.sqrt(w)*dz-((dz.conj()*z).real/w)*Z
    h=np.array([dp+(1-x)*dx/p,dp-(1+x)*dx/p])
    G+=2*h[:,None,:,None]*W
    G=.5*(G+adj(G))
    G-=np.vdot(G,W).real*W
    return score,scale*np.r_[pack(dr),pack(G/norm)]

def initial(n,R,k,mult):
    rng=np.random.default_rng(k+1000)
    if k%4==2:
        return rng.normal(size=2*n+4*n*n*mult)
    y=seed(n,R,k) if k%3==0 or n!=3 else special(n,0.,k)
    V=unpack(y,2*n).reshape(2,n,n+1)
    W=V[:,:,:n];Z=V[0,:,n]+V[1,:,n].conj()
    P=W@adj(W)
    l,U=np.linalg.eigh(P)
    if k%3==1:l=np.sqrt(l.clip(0.))*rng.choice([-1.,1.],size=l.shape)
    else:l=np.sqrt(l.clip(0.))
    S=(U*l[:,None,:])@adj(U)
    S=S[:,None]
    if mult>1:
        S=np.concatenate([S,random_vec(rng,(2,mult-1,n,n))*rng.uniform(.01,.09)],axis=1)
    return np.r_[pack(Z),pack(S)]

def check(modes):
    rng=np.random.default_rng(142)
    for mode in modes:
        for m in [1,3,5]:
            n=3;R=fourier(n)
            x,d=rng.normal(size=(2,2*n+4*n*n*m))
            f=lambda x:cost(x,n,R,mode,False,1.14)
            h=5.e-6
            err=abs((f(x+h*d)[0]-f(x-h*d)[0])/(2*h)-f(x)[1]@d)
            if err>5.e-7:raise ArithmeticError(('derivatives',mode,err))
    print('derivative checks passed',flush=True)

def run(job):
    n,k,mode,mult,geo=job
    R=Rm(n,-1/3)
    x=initial(n,R,k,mult)
    rec=[]
    for w,floor in [(6.,0.),(1.,.000001),(1.,.000000006),(1.,0.)]:
        f=lambda v:cost(v,n,R,mode,False,w,floor,geo)
        o=minimize(f,x,jac=True,method='L-BFGS-B',
                   options=dict(ftol=5.e-14,gtol=2.e-9,maxiter=220,maxcor=28,maxls=30))
        if np.isfinite(o.fun):x=o.x
        g=cost(x,n,R,mode,True,geo=geo)
        rec.append(dict(k=k,n=n,mode=mode,mult=mult,geo=geo,floor=floor,weight=w,objective=o.fun,v=x.tolist(),**g))
        if g['cost']>-1.e-9 and floor==0:break
    return rec
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',type=int,default=24)
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--modes',nargs='+',default=['1/full/row1.0','9/full/row1.0','1/2/row1.0','9/2/row1.0'])
    ps.add_argument('--mult',nargs='+',type=int,default=[1])
    ps.add_argument('--n',nargs='+',type=int,default=[3])
    ps.add_argument('--geo',nargs='+',type=float,default=[2/np.pi])
    ps.add_argument('--out',default='results/order-root.jsonl')
    args=ps.parse_args()
    check(args.modes)
    from contextlib import nullcontext
    from types import SimpleNamespace
    runner=nullcontext(SimpleNamespace(map=map)) if args.workers==0 else ProcessPoolExecutor(args.workers)
    with runner as pool,open(args.out,'w') as f:
        for n,m,mode,geo in product(args.n,args.mult,args.modes,args.geo):
            allrows=[]
            for rows in pool.map(run,[(n,39261+i,mode,m,geo) for i in range(args.starts)]):
                for r in rows:
                    allrows.append(r);print(json.dumps(r),file=f,flush=True)
            c=[g for g in allrows if g['ratio'] is not None]
            best=min(c,key=lambda g:g['ratio']) if c else None
            print(n,m,mode,geo,len(c),min(g['estimate'] for g in allrows),
                  None if not c else [best['ratio'],best['k'],best['x0'],best['z0'],best['penalty']],flush=True)
