"""Test of one crossed inequality on partially specified states.
Data: X blocks P,T and the diagonal of C in Q. The relaxed problem
does not require a positive semidefinite completion. Scores are lower bounds.
"""
from cqc import *
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import argparse, json

def adj(v):
    return v.swapaxes(-1,-2).conj()
def T(s):
    y=np.sqrt(np.maximum(s,1.e-24)).clip(0.,1.-1.e-15)
    return np.arctanh(y)/y
def ff(s):
    r=np.sqrt(np.maximum(s,0.)).clip(0.,1.-1.e-15)
    return .5*((1+r)*np.log1p(r)+(1-r)*np.log1p(-r))
def km(x,z,extra,full=False):
    p=x*x;q=abs(z)**2;r=q if not full else z.real*z.real
    h=T(p+q);k=T(p);l=T(r)
    c=np.divide(1./np.maximum(1.-p,1e-20)-k,2*p,out=np.full_like(p,1/3),where=p>3.e-8)
    return (2*(ff(p+q)-ff(p)-ff(r))-extra*k*q,2*x*(h-k-extra*q*c),
            2*((h-extra*k)*z-l*(z.real if full else z)))

def eig(x):
    y,U=np.linalg.eigh(x)
    return y.clip(2.e-16),U
def mean(a,b):
    x,y=np.broadcast_arrays(a[:,None],b)
    q=np.log(x/y)
    use=abs(x-y)<.01*x
    q[use]=np.log1p((x[use]-y[use])/y[use])
    return np.divide(x-y,q,out=(x+y)/2,where=abs(q)>1.e-8)
def partial(a,b,L,Z):
    # d Tr G* Omega_{a,b}(G) / d a, with a and b diagonal
    d=a[:,None]-a
    x=np.log(a[:,None])-np.log(b)
    u=np.divide(1.-L/a[:,None],x,out=.5-x/6+x*x/24,where=abs(x)>1.e-5)
    v=np.divide(L[:,None,:]-L[None,:,:],d[:,:,None],
          out=(u[:,None,:]+u[None,:,:])/2,where=abs(d[:,:,None])>1.e-7*(a[:,None]+a)[:,:,None])
    return np.einsum('ijk,ik,jk->ij',v,Z,Z.conj())
def gramder(A,B,L,Z):
    a,U=A;b,V=B
    return (U@partial(a,b,L,Z)@adj(U),V@partial(b,a,L.T,adj(Z))@adj(V))
def red(x,R):
    return np.diag(adj(R)@x@R).real
def met(P,Q,R,loss):
    beta=P+Q
    h=P-Q
    p,q=np.array([red(m,R) for m in (P,Q)]).clip(1e-25)
    a,U=eig(beta)
    if loss=='exact':
        def lm(v):
            d,V=eig(v)
            return (V*np.log(d))@adj(V)
        g=(U*np.log(a))@adj(U)
        x=2*(lm(P)-g-(R*np.log(p/(p+q)))@adj(R))
        y=2*(lm(Q)-g-(R*np.log(q/(p+q)))@adj(R))
        return np.vdot(x,P).real+np.vdot(y,Q).real,x,y
    L=mean(a,a)
    z=(adj(U)@h@U)/L
    F=(p-q)/(p+q)
    Dh=U@z@adj(U)-(R*F)@adj(R)
    Db=(R*(F*F))@adj(R)-2*U@partial(a,a,L,z)@adj(U)
    return np.vdot(Dh,h).real,Db+2*Dh,Db-2*Dh

def obj(v,n,R,loss='metric',full=False,detail=False,weight=1.,floor=0.):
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
    L0,G1,G2=met(P,Q,R,loss)
    # Collapse C by the Schur complement of the full BKM matrix
    a,U=eig(P);b,V=eig(Q)
    L=mean(a,b)
    E=(U[:,:,None]*V.conj()[:,None,:]).reshape(n,n*n)
    D=2*(E*L.ravel())@adj(E)
    w=np.linalg.solve(D,p*z)
    Z=adj(U)@(w[:,None]*V)
    C=U@(L*Z)@adj(V)
    cv=np.vdot(p*z,w).real
    g1,g2=gramder((a,U),(b,V),L,Z)
    G1-=2*g1;G2-=2*g2
    phi,dx,dz=km(x,z,1.,full)
    m,u0,v0=km(x0,z0,0.,full)
    score=L0+cv+p@phi-m
    chi,ax,az=km(x,z,0.,full)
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
    dp=phi-u0*x+((2*w-v0).conj()*z).real
    dz=p*(dz+2*w-v0)
    dr=amp*dz-((dz.conj()*z).real/ww)*W
    dx=p*(dx-u0)-(dz.conj()*z).real*x/(1-x*x)
    G1+=np.diag(dp+(1-x)*dx/p)
    G2+=np.diag(dp-(1+x)*dx/p)
    D=np.stack([G1,G2])
    cent=np.vdot(D,np.stack([P,Q])).real
    grad=np.empty_like(X)
    grad[:,:,:n]=2*((D-cent*np.eye(n))@X0)/nr
    grad[:,:,n]=dr,dr.conj()
    if detail:
        chi=2*(np.dot(p,km(x,z,0.,full)[0])-m)/2.
        state=np.block([[P,C],[adj(C),Q]])
        spec=np.linalg.eigvalsh(state)
        realgap=info(state,bases=[(fourier(2),np.eye(n)),(I2,R)])['gap'] if spec.min()>=-1.e-13 else None
        return dict(score=score,loss=L0,cost=chi,residual=score-L0-chi,x=x.tolist(),p=p.tolist(),
                    z=z.real.tolist(),im=z.imag.tolist(),spectrum=spec.tolist(),direct=realgap,
                    v=v.tolist())
    return score,scale*pack(grad)

def Rm(n,c):
    if n!=2:return fourier(n)
    l,m=np.sqrt((1+c)/2),np.sqrt((1-c)/2)
    return np.array([[l,-m],[m,l]],complex)
def check():
    rng=np.random.default_rng(7102)
    for n in [2,3,4]:
        R=Rm(n,-1/3)
        for j in range(3):
            x,d=rng.normal(size=(2,4*n*(n+1)))
            for loss in ('metric','exact'):
                for full in (False,True):
                    def f(y):
                        return obj(y,n,R,loss,full)
                    e=1.e-5
                    err=(f(x+e*d)[0]-f(x-e*d)[0])/(2*e)-f(x)[1]@d
                    if abs(err)>2.e-7:raise ArithmeticError((n,j,loss,full,err))
                    g=obj(x,n,R,loss,full,True)
                    if min(g['loss'],g['residual'])<-1.e-8:
                        raise ArithmeticError(g)

def seed(n,R,k):
    rng=np.random.default_rng(k)
    x=random_vec(rng,(2,n,n+1))
    if k%6 in [1,2,3,4]:
        if k%6==1:
            v=unit(random_vec(rng,n))
            M=np.eye(n)-.96*proj(v)
            H=R@np.diag(rng.uniform(-1.,1.,n))@adj(R)
        elif n>2:
            q=ket(n);r=R[:,0]
            P=proj(q)+proj(unit(r-q*np.vdot(q,r)))
            y=rng.uniform(.04,.96)
            M=np.sqrt(y/2)*P+np.sqrt((1-y)/(n-2))*(np.eye(n)-P)
            H=2*proj(r)-np.eye(n)
        else:
            M=np.eye(n)
            H=2*proj(R[:,0])-M
        u=rng.uniform(.11,.58);w=rng.uniform(.05,.33)
        if k%2:w*=-1
        for l,j in enumerate([1,-1]):
            a=(1+j*u)*np.eye(n)+w*j*H
            e,V=np.linalg.eigh(a)
            x[l,:,:n]=M@((V*np.sqrt(np.maximum(e,1.e-6)))@adj(V))+.01*random_vec(rng,(n,n))
        x[:,:,n]=.15+np.arange(n)[None,:]*.04*np.sign(w)+rng.normal(size=(2,n))*.02
    if k%4==0:x=x.real+0j
    return pack(x/np.linalg.norm(x))

def run(job):
    n,c,k,loss,full=job;R=Rm(n,c)
    x=seed(n,R,k)
    o=minimize(obj,x,args=(n,R,loss,full),jac=True,method='L-BFGS-B',
               options=dict(maxiter=265,ftol=5.e-15,gtol=3.e-9,maxcor=25))
    return dict(n=n,c=c,k=k,mode=loss,full=full,it=o.nit,**obj(o.x,n,R,loss,full,True))
if __name__=='__main__':
    ps=argparse.ArgumentParser();ps.add_argument('--starts',type=int,default=16)
    ps.add_argument('--workers',type=int,default=3)
    ps.add_argument('--out',default='results/coherence-relaxation.jsonl')
    args=ps.parse_args();check()
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as f:
        for n,c in [(3,0.),(2,-1/3),(4,0.),(2,-.58)]:
            for loss,full in [('metric',False),('exact',True)]:
                vals=[]
                for g in pool.map(run,[(n,c,21561+i,loss,full) for i in range(args.starts)]):
                    vals.append(g);print(json.dumps(g),file=f,flush=True)
                print(n,c,loss,sum(d['score']<-1e-7 for d in vals),
                    {k:v for k,v in min(vals,key=lambda v:v['score']).items() if k!='v'},flush=True)
