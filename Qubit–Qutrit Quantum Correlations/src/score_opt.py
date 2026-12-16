"""Falsification tests for progressively stronger odd coherence estimates.
A negative objective rejects a proposed bound only. It is not a violation
by a physical state. Recheck the unreduced BKM relaxation for every probe.
"""
from coherence_relax import *
from coherence_ratios import special
def quadrature(k=10):
    t,w=np.polynomial.legendre.leggauss(k)
    t=(1+t)/2
    return t*t,w*t*t/2
u,mu=quadrature(12)
def avg(M):
    return (adj(M)+M)/2
def residual(P,Q,R,x,z,mode):
    B=P+Q
    H=P-Q
    if mode.startswith('geo'):
        from geometric import sqmat,rootder,Td,T as transfer
        p=B.diagonal().real
        a,U=eig(P);b,V=eig(Q)
        S=sqmat(a,U);M=sqmat(b,V)
        g=np.sqrt(1-x*x)
        tau=transfer(x*x)
        d=tau*z
        W=np.diag(p*g)-2*S*M.conj()
        q=2/np.pi if mode.startswith(('geoamp','geosbt','geogeo','geoavg')) or mode=='geo' else float(mode[3:])
        y=W@d
        ds=-2*q*d[:,None]*M*d.conj()
        dt=-2*q*d.conj()[:,None]*S*d
        db=np.diag(q*g*abs(d)**2)
        dx=q*(-p*x/g*abs(d)**2+2*Td(x)*(y.conj()*z).real)
        dz=2*q*tau*y
        return q*np.vdot(d,y).real,db+rootder(a,U,ds),db+rootder(b,V,dt),dx,dz
    y=1/(1-u[:,None]*x*x)
    w=y*z
    if mode.endswith('one'):
        zm=(mu@w)*3
        w=np.broadcast_to(zm,w.shape)
    if mode.startswith('score'):
        p=red(B,R)
        f=red(H,R)/p
        F=(R*f)@adj(R)
        D=F-np.diag(x)
        energy=np.vdot(B,D@D).real+1.e-22
        b=(F@B).diagonal().real
        fh=(F@H).diagonal()
        fb=(F@B).diagonal()
        scores=fh.real-b*x+1j*(fb.imag-x*fh.imag)
        v=w@scores
        val=(mu@abs(v)**2)/energy
        grad=2*mu*v/energy
        g=grad.conj()@w
        gh=g.real-1j*x*g.imag
        gb=-g.real*x+1j*g.imag
        dw=grad[:,None]*scores.conj()
        dx=-b*g.real+fh.imag*g.imag
        quad=-val/energy
        db=avg(gb[:,None]*F)+quad*(D@D)
        dh=avg(gh[:,None]*F)
        df=avg(H*gh+B*gb)+quad*(B@D+D@B)
        dx-=quad*(B@D+D@B).diagonal().real
        gf=red(df,R)/p
        dh+=(R*gf)@adj(R)
        db-=(R*(gf*f))@adj(R)
        gp,gq=db+dh,db-dh
    else:
        # Y=P diag(t)-diag(s)Q; basic projection via SLD.
        t=(1-x)*w;s=(1+x)*w
        Y=P*t[:,None,:]-s[:,:,None]*Q
        if mode.startswith('herm'):
            Y=avg(Y)
            a,U=eig(B)
            K=U@((adj(U)@Y@U)*2/(a[:,None]+a))@adj(U)
        else:
            a,U=eig(P);b,V=eig(Q)
            K=U@((adj(U)@Y@V)/(a[:,None]+b))@adj(V)
        T=mu[:,None,None]*K
        val=np.vdot(T,Y).real
        gp=2*avg((T*t.conj()[:,None,:]).sum(0))-(K@adj(T)).sum(0)
        gq=-2*avg((s.conj()[:,:,None]*T).sum(0))-(adj(T)@K).sum(0)
        dt=2*(P@T).diagonal(axis1=1,axis2=2)
        ds=-2*(T@Q).diagonal(axis1=1,axis2=2)
        dx=((ds-dt).conj()*w).sum(0).real
        dw=(1+x)*ds+(1-x)*dt
    if mode.endswith('one'):
        dw=3*mu[:,None]*dw.sum(0)
    dz=(dw*y).sum(0)
    dx+=2*x*np.sum(u[:,None]*y*y*(dw.conj()*z).real,axis=0)
    return val,gp,gq,dx,dz

def loss_test(v,n,R,mode,detail=False,weight=1.,floor=0.):
    loss='metric'
    X=unpack(v,2*n).reshape(2,n,n+1)
    X0=X[:,:,:n]
    r=X[:,:,n]
    raw=X0@adj(X0)
    eps=1.e-11
    nr=np.vdot(X0,X0).real+eps*2*n
    P,Q=(raw+eps*np.eye(n))/nr
    beta=P+Q
    H=P-Q
    p=beta.diagonal().real
    x=(H.diagonal().real/p).clip(-1.+1e-13,1.-1e-13)
    # Parametrize the transverse directions by an open disk
    W=r[0]+r[1].conj()
    ww=1.+abs(W)**2
    amp=np.sqrt(np.maximum(0.,1.-x*x)/ww)
    z=amp*W
    x0=x@p;z0=z@p
    if mode.startswith(('geosbt','geogeo','geoavg')):
        from field_root import root_loss
        from geometric import rootder,sqmat
        a,U=eig(P);b,V=eig(Q)
        Lmat=adj(R)@np.stack([sqmat(a,U),sqmat(b,V)])@R
        L0,G=root_loss(Lmat,mode[3:6])
        k=float(mode[6:])
        D=2*k*R@G@adj(R)
        L0*=2*k
        G1=rootder(a,U,D[0]);G2=rootder(b,V,D[1])
    elif mode.startswith('geoamp'):
        from amplitude import amplitude
        k=float(mode[6:])
        L0,G1,G2=[k*v for v in amplitude(P,Q,R)]
    else:
        L0,G1,G2=met(P,Q,R,loss)
    cv,P1,Q1,rx,rz=residual(P,Q,R,x,z,mode)
    G1+=P1;G2+=Q1
    phi,dx,dz=km(x,z,0.)
    m,u0,v0=km(x0,z0,0.)
    score=L0+cv+p@phi-m
    E=p@phi-m
    if detail:
        return dict(estimate=score,cost=E,loss=L0,residual=cv,ratio=None if E>=-1.e-9 else -(cv+L0)/E)
    scale=1.
    if floor:
        den=np.hypot(E,floor)
        numer=L0+cv+10*floor
        score=numer*2./(den-E)
        scale=2./(den-E)
        weight=numer/den
    else:score+=(weight-1.)*E
    dp=weight*(phi-u0*x-(v0.conjugate()*z).real)
    dz=p*weight*(dz-v0)+rz
    dr=amp*dz-((dz.conj()*z).real/ww)*W
    dx=p*weight*(dx-u0)+rx-(dz.conj()*z).real*x/(1-x*x)
    G1+=np.diag(dp+(1-x)*dx/p)
    G2+=np.diag(dp-(1+x)*dx/p)
    D=np.stack([G1,G2])
    cent=np.vdot(D,np.stack([P,Q])).real
    grad=np.empty_like(X)
    grad[:,:,:n]=2*((D-cent*np.eye(n))@X0)/nr
    grad[:,:,n]=dr,dr.conj()
    return score,scale*pack(grad)

def check_test(modes):
    rng=np.random.default_rng(732)
    for mode in modes:
        for _ in range(8):
            n=3;R=fourier(n)
            x,d=rng.normal(size=(2,4*n*(n+1)))
            f=lambda x:loss_test(x,n,R,mode,False,1.14)
            h=5.e-6
            err=abs((f(x+h*d)[0]-f(x-h*d)[0])/(2*h)-f(x)[1]@d)
            if err>5.e-7:raise ArithmeticError(('derivatives',mode,err))
            m=loss_test(x,n,R,mode,True);j=obj(x,n,R,'metric',False,True)
            if not mode.startswith(('geoamp','geosbt','geogeo','geoavg')) and m['estimate']>j['score']+1.e-10:raise ArithmeticError((mode,m,j))
    print('derivative and comparison checks passed',flush=True)

def run(job):
    mode,k,n,c=job
    R=Rm(n,c)
    x=seed(n,R,k) if k%3==0 else special(n,c,k)
    rec=[]
    for w,floor in [(6.,0.),(1.,.000001),(1.,.000000006),(1.,0.)]:
        f=lambda v:loss_test(v,n,R,mode,False,w,floor)
        o=minimize(f,x,jac=True,method='L-BFGS-B',
                   options=dict(ftol=5.e-14,gtol=2.e-9,maxiter=210,maxcor=28,maxls=30))
        if np.isfinite(o.fun):x=o.x
        g=loss_test(x,n,R,mode,True)
        upper=obj(x,n,R,'metric',False,True)
        if not mode.startswith(('geoamp','geosbt','geogeo','geoavg')) and g['estimate']>upper['score']+1.e-8:
            raise ArithmeticError(('projection',mode,g,upper))
        rec.append(dict(k=k,n=n,c=c,mode=mode,floor=floor,weight=w,objective=o.fun,
               base=upper['score'],direct=upper['direct'],x=upper['x'],z=upper['z'],im=upper['im'],
               p=upper['p'],v=x.tolist(),**g))
        if g['cost']>-1.e-9 and floor==0:break
    return rec
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',type=int,default=24)
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--modes',nargs='+',default=['score','herm','oddone','odd'])
    ps.add_argument('--out',default='results/odd.jsonl')
    args=ps.parse_args()
    check_test(args.modes)
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for mode in args.modes:
            allrows=[]
            for rows in pool.map(run,[(mode,39261+i,3,0.) for i in range(args.starts)]):
                for r in rows:
                    allrows.append(r);print(json.dumps(r),file=f,flush=True)
            candidates=[g for g in allrows if g['ratio'] is not None]
            print(mode,len(candidates),min(g['estimate'] for g in allrows),flush=True)
            if candidates:print({k:v for k,v in min(candidates,key=lambda g:g['ratio']).items()
                  if k not in ['v','H','B','spectrum']},flush=True)
