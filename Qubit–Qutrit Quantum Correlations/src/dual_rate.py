"""A smooth 15-parameter chart for the global trace inequality and its derivatives.

Use centred likelihood ratios with fixed row and column marginals. Optimizing the
radial derivative is a stronger proposal and is not a test for a negative gap by
itself. The gradient includes the response of the logistic normalization.
"""
from cqc import *
from functools import lru_cache
from scipy.special import expit,logsumexp
from scipy.optimize import brentq,minimize
from concurrent.futures import ProcessPoolExecutor
import argparse,json
def adj(x):return x.conj().T
@lru_cache(None)
def traceless(n):
    diag=np.array([unit((np.arange(n)<j)-j*(np.arange(n)==j)) for j in range(1,n)])
    H=[np.diag(u) for u in diag]
    for i in range(n):
        for j in range(i):
            e=np.outer(ket(n,i),ket(n,j))/np.sqrt(2.)
            H.extend((e+e.T,1j*(e-e.T)))
    return np.array(H),diag

def gibbs(A):
    l,U=np.linalg.eigh(A)
    v=logsumexp(l)
    p=np.exp(l-v)
    s=(U*p)@adj(U)
    w=l[:,None]-l
    L=np.divide(p[:,None]-p,w,out=(p[:,None]+p)/2,where=abs(w)>2.e-7)
    def derivative(G):
        return U@(L*(adj(U)@G@U))@adj(U)-np.vdot(s,G).real*s
    return s,v,derivative

def rows(q,p,d):
    """q is the Alice plus probability, p the Bob marginal, d a logit vector."""
    a=np.log(q)-np.log1p(-q)
    def balance(t):
        if q>.5:return (1.-q)-p@expit(-d-t)
        return p@expit(d+t)-q
    L=a-d.max()-1;R=a-d.min()+1
    t=brentq(balance,L,R,xtol=8.e-15)
    h=d+t
    s=expit(h);z=expit(-h)
    U=np.stack([-np.logaddexp(0.,-h)-np.log(q),-np.logaddexp(0.,h)-np.log1p(-q)])
    def pull(W):
        v=W[0]*z-W[1]*s
        m=v.sum()/(p@(s*z))
        return m-W[0].sum()/q+W[1].sum()/(1.-q),-s*m,v-m*p*s*z
    return U,pull

@lru_cache(None)
def choices(n,c=0.):
    if n!=2 or c==0.:F=fourier(n)
    else:
        a,b=np.sqrt((1+c)/2),np.sqrt((1-c)/2)
        F=np.array([[a,b],[b,-a]])
    return [(A,B,np.kron(A,B)) for A,B in ((I2,np.eye(n)),(fourier(2),F))]

def chart(u,n=3,c=0.,mode='rate',full=False):
    # log marginal Hamiltonians and two vectors of conditional log odds
    l=3+n*n-1
    P,_=traceless(2);R,T=traceless(n)
    A=np.einsum('i,ijk->jk',u[:3],P)
    B=np.einsum('i,ijk->jk',u[3:l],R)
    a,b0,da=gibbs(A)
    b,b1,db=gibbs(B)
    V=np.kron(A,np.eye(n))+np.kron(I2,B)-(b0+b1)*np.eye(2*n)
    S=np.zeros_like(V)
    items=[]
    for (W,J,Q),e in zip(choices(n,c),u[l:].reshape(2,n-1)):
        p=(adj(J)@b@J).diagonal().real
        q=(adj(W)@a@W)[0,0].real.clip(1.e-14,1-1.e-14)
        v,pull=rows(q,p,e@T)
        h=np.exp(-v.ravel())
        V+=(Q*v.ravel())@adj(Q)
        S+=(Q*(1-h))@adj(Q)
        items.append((W,J,Q,h,pull))
    y,F,dy=gibbs(V)
    rate=np.vdot(y,S).real
    if full:
        return dict(F=F,rate=rate,rho=y,alpha=a,beta=b,inv=[h for W,J,Q,h,pull in items])
    if mode=='rate':
        value=rate
        K=dy(S)
    elif mode=='trace':
        value=F
        K=y
    else:raise ValueError(mode)
    G,H=reduce(K)
    G-=np.trace(K).real*a;H-=np.trace(K).real*b
    D=np.zeros_like(a);E=np.zeros_like(b);L=[]
    for W,J,Q,h,pull in items:
        M=(adj(Q)@K@Q).diagonal().real.copy()
        if mode=='rate':M+=h*(adj(Q)@y@Q).diagonal().real
        g,j,k=pull(M.reshape(2,n))
        D+=g*proj(W[:,0]);E+=(J*j)@adj(J);L.extend(T@k)
    grad=np.r_[np.einsum('ijk,kj->i',P,G+da(D)).real,
        np.einsum('ijk,kj->i',R,H+db(E)).real,L]
    return -value,-grad

def check():
    for n,c in [(2,-1/3),(2,0.),(3,0.),(4,0.)]:
        rng=np.random.default_rng(n+5629)
        x,d=rng.normal(size=(2,n*n+2*n))
        h=1.e-5
        for mode in ['trace','rate']:
            f=lambda u:chart(u,n,c,mode)
            if abs((f(x+h*d)[0]-f(x-h*d)[0])/(2*h)-f(x)[1]@d)>3.e-8:
                raise ArithmeticError((n,c,mode,'gradient'))
        m=chart(x,n,c,full=True)
        y=m['rho'];a=m['alpha'];b=m['beta']
        from dual import lm
        def test(t):
            H=np.kron(lm(a),np.eye(n))+np.kron(I2,lm(b))
            for (W,J,Q),inv in zip(choices(n,c),m['inv']):
                p=(adj(Q)@np.kron(a,b)@Q).diagonal().real.reshape(2,n)
                r=p/inv.reshape(2,n)
                if any(max(abs(p.sum(i)-r.sum(i)))>3.e-13 for i in [0,1]):
                    raise ArithmeticError('centering')
                H+=(Q*np.log1p(t*(1/inv-1)))@adj(Q)
            return logsumexp(np.linalg.eigvalsh(H))
        if abs(m['F']-test(1))>1.e-11:raise ArithmeticError('F')
        if abs((test(1+h)-test(1-h))/(2*h)-m['rate'])>1.e-7:raise ArithmeticError('rate')
        z=info(y,bases=[(W,J) for W,J,Q in choices(n,c)])
        if z['gap']+m['F']>2.e-12:raise ArithmeticError('variational inequality')
def worker(job):
    n,c,mode,seed=job
    rng=np.random.default_rng(seed)
    x=rng.normal(size=n*n+2*n)
    x[:3]*=[.47,.47,.015]
    k=n*n+2
    x[k:]*=rng.choice([.05,.5,1.6])
    if n==3 and seed%3!=2:
        w=unit([0.,1.,-1.])
        x[3:k]=(-1 if seed%3==0 else 1)*rng.uniform(3.,12.)*np.einsum('ijk,kj->i',traceless(n)[0],proj(w)).real
        x[3:k]+=.03*rng.normal(size=k-3)
    if n==2 and seed%2==1:x[3:k]*=[.05,.33,.001]
    if n==4 and seed%2==0:
        v=unit([1.,0.,1.,0.]);w=unit([0.,1.,0.,-1.])
        x[3:k]=5*np.einsum('ijk,kj->i',traceless(n)[0],proj(v)+proj(w)).real
    out=minimize(chart,x,args=(n,c,mode),jac=True,method='L-BFGS-B',bounds=[(-5.,5.)]*3+
        [(-13.,13.)]*(k-3)+[(-7.,7.)]*(2*n-2),options=dict(maxiter=420,maxcor=22,ftol=1.e-15,gtol=2.e-10))
    m=chart(out.x,n,c,full=True)
    z=info(m['rho'],bases=[(W,J) for W,J,Q in choices(n,c)])
    return dict(seed=seed,n=n,c=c,mode=mode,x=out.x.tolist(),score=-out.fun,F=m['F'],
                rate=m['rate'],steps=out.nit,**z)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=3);p.add_argument('--starts',type=int,default=48)
    a=p.parse_args()
    check()
    with ProcessPoolExecutor(a.workers) as pool,open('results/dual-rate.jsonl','w') as f:
        for n,c in [(3,0.),(2,-1/3),(4,0.),(2,-.52)]:
            for mode in ['rate','trace']:
                jobs=[(n,c,mode,402100+i) for i in range(a.starts if n==3 else max(a.starts//3,5))]
                records=list(pool.map(worker,jobs))
                for r in records:print(json.dumps(r),file=f,flush=True)
                w=max(records,key=lambda j:j['score'])
                print({k:v for k,v in w.items() if k!='x'},flush=True)
