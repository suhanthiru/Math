"""Search for a failure of a sufficient condition with one binary Q and full R.
X is the diagonal Alice observable, q the first coordinate. F is the variable
R score, shifted and scaled so that q.F.q=0 and q.F^2.q=1. The angle is
a fraction of pi/2. All states are real for this search. E<0 is targeted.
"""
from coherence_relax import *
Q0=np.array([[1.,0.,0.],[0.,1.,1.]])
def dirF(theta):
    a=np.cos(theta*np.pi/2)/np.sqrt(2)
    b=np.sin(theta*np.pi/2)/np.sqrt(2)
    return np.array([[0.,1.,0.],[1.,a,b],[0.,b,-a]])

def metf(P,Q,F):
    H=P-Q
    B=P+Q
    a,U=eig(B)
    L=mean(a,a)
    z=(U.T@H@U)/L
    mu=np.vdot(B,F)
    A=F-mu*np.eye(3)
    f=A*(np.vdot(H,A)/np.vdot(B,A@A))+H.trace()*np.eye(3)
    Dh=U@z@U.T-f
    Db=f@f-2*U@partial(a,a,L,z)@U.T
    return np.vdot(Dh,H),Db+2*Dh,Db-2*Dh

def obj(v,F,detail=False,weight=1.,floor=0.):
    n=3
    X0=v[:18].reshape(2,3,3)
    raw=X0@adj(X0)
    eps=1.e-11
    nr=np.vdot(X0,X0).real+eps*2*n
    P,Q=(raw+eps*np.eye(n))/nr
    beta=P+Q
    H=P-Q
    p=Q0@beta.diagonal()
    x=((Q0@H.diagonal())/p).clip(-1.+1e-13,1.-1e-13)
    W=v[18:]
    ww=1.+abs(W)**2
    amp=np.sqrt(np.maximum(0.,1.-x*x)/ww)
    z=amp*W
    x0=x@p;z0=z@p
    L0,G1,G2=metf(P,Q,F)
    # Collapse C by the Schur complement of the full BKM matrix
    a,U=eig(P);b,V=eig(Q)
    L=mean(a,b)
    E=Q0@(U[:,:,None]*V.conj()[:,None,:]).reshape(n,n*n)
    D=2*(E*L.ravel())@adj(E)
    w=np.linalg.solve(D,p*z)
    Z=adj(U)@((Q0.T@w)[:,None]*V)
    C=U@(L*Z)@adj(V)
    cv=np.vdot(p*z,w).real
    g1,g2=gramder((a,U),(b,V),L,Z)
    G1-=2*g1;G2-=2*g2
    phi,dx,dz=km(x,z,1.)
    m,u0,v0=km(x0,z0,0.)
    score=L0+cv+p@phi-m
    chi,ax,az=km(x,z,0.)
    E=p@chi-m
    scale=1.
    if not detail:
        if floor:
            den=np.hypot(E,floor)
            numer=L0+cv+p@phi-m-E+10*floor
            score=numer*2./(den-E)
            scale=2./(den-E)
            weight=numer/den
        else:
            score+=(weight-1.)*E
        phi+=(weight-1.)*chi
        dx+=(weight-1.)*ax
        dz+=(weight-1.)*az
        u0*=weight
        v0*=weight
    dp=phi-u0*x+(2*w-v0)*z
    dz=p*(dz+2*w-v0)
    dr=amp*dz/ww
    dx=p*(dx-u0)-dz*z*x/(1-x*x)
    G1+=np.diag(Q0.T@(dp+(1-x)*dx/p))
    G2+=np.diag(Q0.T@(dp-(1+x)*dx/p))
    DD=np.stack([G1,G2])
    cent=np.vdot(DD,np.stack([P,Q]))
    if detail:
        state=np.block([[P,C],[C.T,Q]])
        spec=np.linalg.eigvalsh(state)
        if spec.min()>=-1.e-11:
            if F[1,2]==0.:
                # Split the degenerate eigenspace equally, so the q probabilities
                # are all 1/3. An arbitrary eigensolver basis need not do this.
                U0=np.array([[1/np.sqrt(3)]*3,
                     [np.sqrt(2/3),-1/np.sqrt(6),-1/np.sqrt(6)],
                     [0.,1/np.sqrt(2),-1/np.sqrt(2)]])
            else:
                U0=np.linalg.eigh(F)[1]
            if not np.allclose(U0[0]**2,1/3,rtol=0,atol=2.e-9):raise ArithmeticError('angles')
            u,t=tables(state,bases=[(fourier(2),np.eye(3)),(I2,U0)])
            alpha,_=reduce(state)
            actual=S(alpha)+S(beta)-S(state)-MI(u@Q0.T)-MI(t)
        else:actual=None
        return dict(score=score,loss=L0,cost=E,residual=score-L0-E,x=x.tolist(),p=p.tolist(),
                    z=z.tolist(),spectrum=spec.tolist(),direct=actual,
                    v=v.tolist(),B=beta.tolist(),H=H.tolist())
    grad=np.r_[(2*((DD-cent*np.eye(3))@X0)/nr).ravel(),dr]
    return score,scale*grad

def check():
    rng=np.random.default_rng(73931)
    for k in range(4):
        F=dirF(rng.random())
        v=rng.normal(size=20)
        f,g=obj(v,F)
        u=rng.normal(size=20)
        h=1.e-5
        err=abs((obj(v+h*u,F)[0]-obj(v-h*u,F)[0])/(2*h)-g@u)
        if err>2.e-6:raise ArithmeticError(err)
    print('gradient checks passed')

def initial(k,F):
    rng=np.random.default_rng(k)
    if k%5==0:return rng.normal(size=20)
    w=10.**rng.uniform(-2.5,-.1) if k%3!=1 else rng.uniform(.2,.99)
    B=np.diag([w/2,w/2,1.-w])
    H=np.eye(3)*rng.uniform(.08,.5)+F*rng.uniform(-.4,.4)
    B=np.sqrt(B)
    a=[]
    for sign in [1,-1]:
        d,Q=np.linalg.eigh((np.eye(3)+sign*H)/2)
        a.extend((B@(Q*np.sqrt(d.clip(.0003)))@Q.T+.003*rng.normal(size=(3,3))).ravel())
    x=(Q0@np.diag(B@H@B))/(Q0@np.diag(B@B))
    z=np.clip(rng.uniform(.12,.6)-rng.uniform(.3,1.8)*(x-x.mean()),.01,.9)
    return np.r_[a,z/np.sqrt(np.maximum(1.-x*x-z*z,.04))]

def calc(job):
    t,k=job
    F=dirF(t)
    x=initial(k,F)
    rec=[]
    for w,floor in [(6.,0.),(1.,.000001),(1.,.000000003),(1.,0.)]:
        o=minimize(lambda v:obj(v,F,False,w,floor),x,jac=True,method='L-BFGS-B',
                   options=dict(ftol=8.e-14,gtol=3.e-9,maxiter=200,maxcor=28,maxls=30))
        if np.isfinite(o.fun):x=o.x
        g=obj(x,F,True)
        rec.append(dict(k=k,t=t,floor=floor,weight=w,objective=o.fun,
                   ratio=-(g['loss']+g['residual'])/g['cost'] if g['cost']<-1.e-9 else None,**g))
        if g['cost']>-1.e-9 and floor==0:break
    return rec
if __name__=='__main__':
    ps=argparse.ArgumentParser()
    ps.add_argument('--starts',type=int,default=16)
    ps.add_argument('--workers',type=int,default=4)
    ps.add_argument('--angles',type=float,nargs='+',default=[0.,.01,.1,.25,.5,.75,1.])
    ps.add_argument('--out',default='results/single.jsonl')
    args=ps.parse_args();check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for t in args.angles:
            allrows=[]
            for rows in pool.map(calc,[(t,30145+i) for i in range(args.starts)]):
                for r in rows:
                    allrows.append(r);print(json.dumps(r),file=f,flush=True)
            candidates=[g for g in allrows if g['ratio'] is not None]
            print(t,len(candidates),min(g['score'] for g in allrows),flush=True)
            if candidates:print({k:v for k,v in min(candidates,key=lambda g:g['ratio']).items()
                  if k not in ['v','H','B','spectrum']},flush=True)
