"""A centered test for the Gibbs characterization, with the Bob square
root outside the Poisson integral. This only challenges sufficient conditions.
"""
from cqc import *
from dual_rate import choices,traceless,rows,adj
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
import argparse,json

def norm4(A,B,q,rot=True):
    # q is 1/4 times log of the middle factor
    w=q[:,None]+q
    d=w[:,None,:,None]-w[None,:,None,:]
    G=np.exp(w[:,None,:,None]+w[None,:,None,:])
    if rot:
        G*=np.divide(d,np.sinh(d),out=1-d*d/6,where=abs(d)>1.e-5)
        g=np.divide(1.,d,out=0.*d,where=abs(d)>1.e-4)-np.divide(
            1.,np.tanh(d),out=d/3,where=abs(d)>1.e-4)
    else:g=0.
    a=A[:,:,None,None];b=B[None,:,:,None]
    aa=A[None,None,:,:];bb=B.T[:,None,None,:]
    t=G*a*b*aa*bb
    gA=2*(G*b*aa*bb).sum((2,3)).conj()
    gB=2*(G*a*aa*bb).sum((0,3)).conj()
    dq=4*(t.real*(1+g)).sum((1,2,3))
    return t.sum().real,.5*(gA+adj(gA)),.5*(gB+adj(gB)),dq

def normal(v):
    H=.5*(v+adj(v))
    a=np.linalg.norm(H)
    S=H/a
    return S,lambda g:(.5*(g+adj(g))-np.vdot(g,S).real*S)/a

def data(v,n,c):
    k=3
    d=v[:3]
    T,diag=traceless(n)
    # Hermitian roots. A is positive, B can have both signs (a relaxation).
    r=np.hypot(1.,np.linalg.norm(d))
    x,y,z=d/r
    b=bloch(x,y,z)
    A=(b+.5/r*I2)/np.sqrt(1+1/r)
    B,db=normal(unpack(v[3:3+2*n*n],n))
    w=v[3+2*n*n:].reshape(2,n-1)
    tb=[]
    for (U,R,W),e in zip(choices(n,c),w):
        q=(adj(U)@b@U)[0,0].real
        p=(adj(R)@B@B@R).diagonal().real
        l,f=rows(q,p,e@diag)
        tb.append((U,R,W,l.ravel(),f))
    def pull(G,H,gs):
        a=np.zeros_like(A)
        b2=np.zeros_like(B)
        for i in range(2):
            for j in range(2):
                D=G[i*n:i*n+n,j*n:j*n+n]
                a[i,j]=np.vdot(B,D)
                b2+=A[i,j].conj()*D
        a+=H if H is not None else 0.
        k,V=np.linalg.eigh(A)
        h=V@((adj(V)@a@V)/(k[:,None]+k))@adj(V)
        zs=[]
        for (U,R,W,l,f),g in zip(tb,gs):
            gq,gp,ge=f(g.reshape(2,n))
            h+=gq*proj(U[:,0])
            C=(R*gp)@adj(R)
            b2+=B@C+C@B
            zs.extend(diag@ge)
        h=np.array([np.vdot(h,P).real/2 for P in (X,Y,Z)])
        return np.r_[(h-(d@h)*d/r**2)/r,pack(db(b2)),zs]
    return np.kron(A,B),tb,pull,A,B

def calc(v,n,c,mode='r',rot=True,full=False):
    S,tb,pull,A,B=data(v,n,c)
    scores=[];grads=[]
    for j in [1,0]:
        W=tb[j][2];D=tb[1-j][2];V=adj(W)@D
        a=np.exp(tb[1-j][3]*.5)
        U=(V*a)@adj(V)
        t,g,h,q=norm4(U,adj(W)@S@W,tb[j][3]*.25,rot)
        scores.append(t-1.)
        z=[.5*a*(adj(V)@g@V).diagonal().real,q*.25]
        grads.append(pull(W@h@adj(W),None,z if j else z[::-1]))
    e,f=scores
    if full:
        return dict(q=f,r=e,alpha=save_matrix(A@A),eigen=np.linalg.eigvalsh(B).tolist(),
                 beta=save_matrix(B@B),logs=[d[3].tolist() for d in tb])
    if mode=='r':w=1.
    elif mode=='q':w=0.
    elif mode=='avg':w=.5
    else:
        m=float(mode)
        h=np.exp(-m*(e-min(e,f)));k=np.exp(-m*(f-min(e,f)))
        return min(e,f)-np.log((h+k)/2)/m,(h*grads[0]+k*grads[1])/(h+k)
    return w*e+(1.-w)*f,w*grads[0]+(1.-w)*grads[1]
def check():
    rng=np.random.default_rng(7607)
    for n in [2,3,4]:
        for _ in range(4):
            x,d=rng.normal(size=(2,1+2*n*(n+1)))
            for mode in ['q','r','avg']:
                for rot in [True,False]:
                    f=lambda v:calc(v,n,-1/3,mode,rot)
                    t,g=f(x)
                    err=(f(x+1.e-5*d)[0]-f(x-1.e-5*d)[0])/2.e-5-g@d
                    if abs(err)>8.e-8:raise ArithmeticError((n,t,err))
def start(n,c,k):
    rng=np.random.default_rng(k)
    q=ket(n);r=choices(n,c)[1][1][:,0]
    t=unit(r-q*np.vdot(q,r));P=proj(q)+proj(t)
    m=rng.uniform(.005,.995) if n>2 else 1.
    S=random_vec(rng,(n,n))
    if n==4:
        L=np.array([[1.,0,1,0],[0,1.,0,-1]]).T/np.sqrt(2.)
        S=L@L.T+.03*S
    elif k%4:
        S=np.sqrt(m/2)*P+np.sqrt((1-m)/max(n-2,1))*(np.eye(n)-P)+.012*S
    else:S=gram(S)
    x,y,z=rng.uniform(.025,1.2,3)
    if k%5:y=0.
    else:y-=.5
    w=rng.normal(size=(2,n-1))*rng.choice([.15,.8,2.])
    if k%3==2 and n>2:
        d=traceless(n)[1][:,0]
        w=np.outer(rng.uniform(-1.5,1.5,2),d)
    if n==4:w=np.array([[1,-1,1,-1],[1,-1,1,-1]])@traceless(n)[1].T*.8
    return np.r_[x,y,z,pack(S/np.linalg.norm(S)),w.ravel()]

def run(args):
    n,c,k,mode,rot=args
    x=start(n,c,k)
    def fun(y):
        a,g=calc(y,n,c,m,rot)
        return -a,-g
    bounds=[(-3.,3.)]*3+[(None,None)]*(2*n*n)+[(-12.,12.)]*(2*n-2)
    for m in ([mode] if mode!='both' else ['avg',300.,2.e4,1.e6,5.e8]):
        o=minimize(fun,x,jac=True,method='L-BFGS-B',bounds=bounds,
                    options=dict(gtol=1.e-9,ftol=1.e-14,maxiter=220,maxcor=20))
        x=o.x
    e=calc(x,n,c,m,rot,True)
    return dict(n=n,c=c,k=k,mode=mode,rot=rot,it=o.nit,score=-o.fun,
                v=x.tolist(),root_min=min(e['eigen']),**e)
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--starts',type=int,default=20)
    pa.add_argument('--workers',type=int,default=4)
    pa.add_argument('--out',default='results/outer-root.jsonl')
    pa.add_argument('--modes',nargs='+',default=['r','avg','both'])
    pa.add_argument('--angles',type=float,nargs='+',default=[-.3333333333333333])
    a=pa.parse_args();check()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for rot in [True,False]:
            for mode in a.modes:
                for n,c in [(3,0.),(4,0.)]+[(2,c) for c in a.angles]:
                    vs=list(pool.map(run,[(n,c,17511+i,mode,rot) for i in range(a.starts)]))
                    for v in vs:print(json.dumps(v),file=f,flush=True)
                    best=max(vs,key=lambda t:t['score'])
                    print(sum(t['score']>1.e-7 for t in vs),
                        {k:v for k,v in best.items() if k not in ['v','alpha','beta','logs','eigen']},flush=True)
