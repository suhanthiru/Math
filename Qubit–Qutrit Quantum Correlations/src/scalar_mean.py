"""Try to refute scalar bounds using a compressed affinity.
Independent relaxation, no positive semidefinite completion required.
Mode 'j' uses affinity, 't' uses its supporting plane at the mean.
"""
from order_root import *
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

    phi,dx,dz=km(x,z,1.)
    m,u0,v0=km(x0,z0,0.)
    # phi=2k-T(x^2)|z|^2. Target >=0 is L+phi-m+T(1-a^2) B
    raw=p@km(x,z,0.)[0]-m
    E=p@phi-m
    L,G=root_penalty(adj(R)@W@R,mode)
    L*=2;G=2*(R@G@adj(R))
    P,Q=W
    M=2*(P*Q.conj()).sum(0)
    y=M@z
    B=p@abs(z)**2
    A=np.vdot(z,y).real/B
    # h(g)=T(1-g^2) for g>=0, extended by same tangent below 0.005.
    g0=max(.005,A) if method=='j' else max(1.e-5,np.sqrt(1-x0*x0))
    c=max(1.e-10,1.-g0**2)
    tg=T(c)
    fp=(1./(1.-c)-tg)/(2*c) if c>1.e-5 else 1/3+2*c/5+3*c*c/7
    slope=-2*g0*fp
    offs=tg-slope*g0
    if method=='t':
        fpp=(1./(1.-c)**2-3*fp)/(2*c) if c>1.e-5 else 2/5+6*c/7
        u0+=B*x0/g0*(A-g0)*(4*g0*g0*fpp-2*fp)
    cv=B*(offs+slope*A)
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
        return dict(estimate=score-pay,penalty=pay,cost=raw,loss=L,residual=cv+E-raw,ratio=None if raw>=-1.e-9 else -(cv+E-raw+L+pay)/raw,
                    x=x.tolist(),p=p.tolist(),z=z.real.tolist(),im=z.imag.tolist(),q=a.sum(0).tolist(),
                    f=((a[0]-a[1])/a.sum(0)).tolist(),x0=x0,z0=abs(z0),spec=np.linalg.eigvalsh(W).tolist())
    scale=1.
    if floor:
        den=np.hypot(raw,floor)
        numer=L+cv+E-raw+pay+10*floor
        scale=2./(den-raw)
        score=numer*scale
        weight=numer/den
    else:score+=(weight-1.)*raw

    G[0]+=2*slope*z[:,None]*Q*z.conj()
    G[1]+=2*slope*z.conj()[:,None]*P*z
    if weight!=1.:
        u0+=(weight-1.)*km(x0,z0,0.)[1]
        _,dx1,dz1=km(x,z,0.)
        dx+=(weight-1.)*dx1;dz+=(weight-1.)*dz1
    dp=24*rpen*(dxp*x+(dzp.conjugate()*z).real)+phi+(weight-1.)*km(x,z,0.)[0]-u0*x-weight*(v0.conjugate()*z).real+offs*abs(z)**2
    dz=p*(dz-weight*v0+24*rpen*dzp+2*offs*z)+2*slope*y
    dx=p*(dx-u0+24*rpen*dxp)-(dz.conj()*z).real*x/(1-x*x)
    dr=g/np.sqrt(w)*dz-((dz.conj()*z).real/w)*Z
    h=np.array([dp+(1-x)*dx/p,dp-(1+x)*dx/p])
    G+=2*h[:,None,:,None]*W
    G=.5*(G+adj(G))
    G-=np.vdot(G,W).real*W
    return score,scale*np.r_[pack(dr),pack(G/norm)]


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
    ps.add_argument('--modes',nargs='+',default=['1/j/sbt','9/j/sbt','1/t/sbt','9/t/sbt'])
    ps.add_argument('--mult',nargs='+',type=int,default=[1])
    ps.add_argument('--n',nargs='+',type=int,default=[3])
    ps.add_argument('--geo',nargs='+',type=float,default=[2/np.pi])
    ps.add_argument('--out',default='results/scalar-mean.jsonl')
    args=ps.parse_args()
    check(args.modes)
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for n,m,mode,geo in product(args.n,args.mult,args.modes,args.geo):
            allrows=[]
            for rows in pool.map(run,[(n,39261+i,mode,m,geo) for i in range(args.starts)]):
                for r in rows:
                    allrows.append(r);print(json.dumps(r),file=f,flush=True)
            c=[g for g in allrows if g['ratio'] is not None]
            best=min(c,key=lambda g:g['ratio']) if c else None
            print(n,m,mode,geo,len(c),min(g['estimate'] for g in allrows),
                  None if not c else [best['ratio'],best['k'],best['x0'],best['z0'],best['penalty']],flush=True)
