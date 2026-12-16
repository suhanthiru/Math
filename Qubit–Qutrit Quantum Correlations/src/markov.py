"""A quantitative remainder for two local pinchings by Schatten-4 interpolation.
Attack the reinforced crossed bounds using states at arbitrary ranks.
"""
from cqc import *
from dual_rate import choices,adj
from search import logm_pos,likelihood
from scipy.optimize import minimize
from scipy.special import logsumexp
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import argparse,json
def herm(Y):return (Y+adj(Y))/2
def root(A):
    w,V=np.linalg.eigh(A)
    h=np.sqrt(w.clip(1.e-24))
    f=(V*h)@adj(V)
    def der(G):
        return V@((adj(V)@herm(G)@V)/(h[:,None]+h))@adj(V)
    return f,der,(V*np.log(w.clip(1.e-30)))@adj(V)

@lru_cache(None)
def ind(n):
    a,q=np.divmod(np.arange(2*n),n)
    return (a[:,None]==a),(q[:,None]==q),n*a[None,:]+q[:,None]
def kernel(x):
    e=np.abs(x)<1.e-4
    y=np.where(e,1.,x)
    s=np.sinh(y)
    return np.where(e,1.-x*x/6+x**4*7/360,y/s),np.where(e,-x/3+7*x**3/90,(1-y/np.tanh(y))/s)
def markov(z,mode='full'):
    n=len(z)//2
    L,M,J=ind(n)
    p=np.diag(z).real.clip(1.e-23)
    a,da,la=root(z*M)
    b,db,lb=root(z*L)
    w=p**(-.5)
    X=(a*w)@b
    S=(X*X.T).real
    gp=np.zeros_like(p)
    if mode=='none':
        return 0.,np.zeros_like(z),la+lb-np.diag(np.log(p))
    if mode=='simple':
        K=np.ones_like(p)
        T=(1+S.sum())*.5
        D=(1+np.trace(X@X).real)/2
        if abs(T-D)>1.e-10:raise ArithmeticError('trace')
        d=adj(X)
    else:
        q=np.log(p)
        x=.5*(q[J]+q[J.T]-q[:,None]-q)
        K,V=kernel(x)
        T=(K*S).sum()
        d=2*adj(K*X)
        W=S*V
        gp=(np.bincount(J.ravel(),W.ravel(),minlength=2*n)-W.sum(1))/p
    H=da((d@b)*w)*M+db(w[:,None]*(a@d))*L
    gp-=.5*w**3*np.diag(a@d@b).real
    H+=np.diag(gp)
    if mode=='linear':return 1-T,-H,la+lb-np.diag(np.log(p))
    return -np.log(max(T,1.e-30)),-H/max(T,1.e-30),la+lb-np.diag(np.log(p))

def scores(y,c=0.,mode='full',detail=False):
    y=np.asarray(y,dtype=complex)
    n=len(y)//2
    a,b=reduce(y)
    g=-np.kron(logm_pos(a)[0],np.eye(n))-np.kron(I2,logm_pos(b)[0])
    A=choices(n,c)
    for W,J,U in A:
        p=np.diag(adj(U)@y@U).real.reshape(2,n)
        g-=(U*likelihood(p)[0].ravel())@adj(U)
    pairs=[]
    for U in [np.kron(A[1][0],np.eye(n)),np.kron(I2,A[1][1])]:
        z=adj(U)@y@U
        t,G,D=markov(z,mode)
        h=g+U@D@adj(U)
        B=np.trace(y@h).real
        pairs.append((B+t,h+U@G@adj(U),B,t,-logsumexp(np.linalg.eigvalsh(D)) if detail else 0.))
    if detail:return np.array([[r[2],r[3],r[4],r[0]] for r in pairs])
    return np.array([r[0] for r in pairs]),np.array([r[1] for r in pairs])

def cost(x,n,c,mode,temp,bias=0.,minimum=0.):
    W=unpack(x,2*n)
    y=gram(W)
    s,G=scores(y,c,mode)
    if temp==0:
        v=s.mean()
        g=G.mean(0)
    else:
        p=np.exp(temp*(s-s.max()))
        v=s.max()+np.log(p.sum()/2)/temp
        g=np.einsum('i,ijk->jk',p/p.sum(),G)
    if bias or minimum:
        a,b=reduce(y)
        for N,(_,_,U) in zip((Z,X),choices(n,c)):
            z=np.vdot(a,N).real
            if abs(z)<bias:
                v+=2*(bias-abs(z))**2
                g+=4*(abs(z)-bias)*np.sign(z)*np.kron(N,np.eye(n))
            m=np.diag(adj(U)@y@U).real.reshape(2,n)
            L,J=likelihood(m)
            if J<minimum:
                v+=30*(minimum-J)**2
                g+=60*(J-minimum)*(U*L.ravel())@adj(U)
    r=g@W
    k=np.vdot(W,W).real
    return v,pack(2*(r-W*np.vdot(W,r).real/k)/k)
def verify():
    rng=np.random.default_rng(7332)
    from controls import crossed
    for n,c in [(2,-1/3),(3,0.),(4,0.)]:
        x,d=rng.normal(size=(2,8*n*n))
        h=1.e-5;y=gram(unpack(x,2*n))
        for mode in ['none','simple','full','linear']:
            def f(x):return cost(x,n,c,mode,350.,.2,.03)
            if abs((f(x+h*d)[0]-f(x-h*d)[0])/(2*h)-f(x)[1]@d)>1.e-7:
                raise ArithmeticError((n,mode,'gradient'))
            P=scores(y,c,mode,True)
            if (P[:,1]>P[:,2]+2.e-12).any():raise ArithmeticError('trace bound')
            if n==3:
                m=crossed(y)
                if max(abs(P[:,0]-np.array([m['crossed1'],m['crossed2']])))>2.e-13:
                    raise ArithmeticError('ordinary')
        m=scores(y,c,'simple',True);g=scores(y,c,'full',True)
        if (m[:,3]>g[:,3]+1.e-12).any():raise ArithmeticError('strength')
def seed(x,n,c):
    from controls import onplane
    rng=np.random.default_rng(x);m=2*n
    w=unit(random_vec(rng,(m,m)))
    if x%4!=0 and n<=3:
        a=rng.uniform(.055,.33);t=rng.uniform(.02,.3)
        if n==3:
            y=onplane(a,t)
        else:
            y=(np.kron(I2+a*(X+Z),I2)+t*(np.kron(Z,Z)+np.kron(X,c*Z+np.sqrt(1-c*c)*X)))/4
        d,V=np.linalg.eigh(y)
        w=(V*np.sqrt(d.clip(1.e-7)))@adj(V)+[.03,.001,.001,.05][x%4]*w
    if n>3:
        q=ket(n);v=unit(np.ones(n))
        P=np.linalg.qr(np.array([q,v]).T)[0]
        d=rng.uniform(.02,.3)
        M=(np.kron(I2+.2*(X+Z),I2)+d*(np.kron(Z,Z)+np.kron(X,(2/n-1)*Z+2*np.sqrt(n-1)/n*X)))/4
        j,V=np.linalg.eigh(M)
        w[:,:4]=np.kron(I2,P)@(V*np.sqrt(j.clip(1.e-7)))@adj(V)
        w[:,4:]*=1.e-3
    return pack(w)
def trial(job):
    n,c,mode,x=job
    w=seed(x,n,c)
    bias,mi=[(.12,.003),(.3,.04),(.05,.0004),(0.,0.)][(x//3)%4]
    for t in [0,1.e4,1.e6]:
        o=minimize(cost,w,args=(n,c,mode,t,bias,mi),jac=True,method='L-BFGS-B',
                   options=dict(ftol=1.e-15,gtol=2.e-10,maxiter=270,maxcor=18))
        w=o.x
    y=gram(unpack(w,2*n))
    P=scores(y,c,mode,True)
    z=info(y,bases=[(W,J) for W,J,_ in choices(n,c)])
    return dict(n=n,c=c,seed=x,mode=mode,bias=bias,minimum=mi,scores=P.tolist(),score=max(P[:,3]),
                besttrace=max(P[:,0]+P[:,2]),w=w.tolist(),**z)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=3);p.add_argument('--starts',type=int,default=30)
    p.add_argument('--out',default='results/markov.jsonl')
    args=p.parse_args()
    verify()
    from controls import onplane
    for a,b in [(.2,.2),(.2,.0001)]:
        print('example',a,b,*(scores(onplane(a,b),0.,m,True) for m in ['simple','full']),flush=True)
    with ProcessPoolExecutor(args.workers) as pool,open(args.out,'w') as file:
        for n,c in [(3,0.),(2,-1/3),(2,-.48),(4,0.)]:
            for mode in ['simple','full']:
                jobs=[(n,c,mode,12867+i) for i in range(args.starts if n==3 else args.starts//2)]
                r=list(pool.map(trial,jobs))
                for m in r:print(json.dumps(m),file=file,flush=True)
                z=min(r,key=lambda m:m['score'])
                print('case',n,c,mode,{k:v for k,v in z.items() if k not in ('n','c','mode','w')},flush=True)
