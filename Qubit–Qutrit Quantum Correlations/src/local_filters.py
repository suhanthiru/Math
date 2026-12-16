"""Local filters as a second-variation test at hypothetical faithful extrema.
A lower eigenvalue below zero in 'upper' rules out a local minimum
at a stationary point, whereas the 'exact' statistic tests its Hessian
regardless of stationarity. All computations are exploratory.
"""
from joint_hessian import *
def adj(A):
    return A.conj().swapaxes(-2,-1)
def cov(T,M):
    return np.einsum('aij,bji->ab',T,M).real

def cp(A,T):
    l,U=np.linalg.eigh(A)
    l=l.clip(1.e-18)
    C=adj(U)@T@U
    g=(l*l[:,None])*logmean_inverse(l,l[:,None])
    return cov(C*g,C)
def log(A):
    l,U=np.linalg.eigh(A)
    return (U*np.log(l.clip(1.e-18)))@adj(U)
def diag(A):
    return A.diagonal(axis1=-2,axis2=-1).real

def loss(H,L,r):
    # matrix of -2Tr L_W(r) H
    # L_W(r)=WrW* - .5{W*W,r}
    # -2 Tr W*H W r +Tr W* W {r,H}
    d=cov(adj(L),L@(H@r+r@H)-2*H@L@r)
    return (d+d.T)/2

def filt(r,side=0,detail=False):
    n=len(r)//2
    a,b=reduce(r)
    k=3 if side==0 else n*n-1
    D=design(n)[:3] if side==0 else design(n)[3:n*n+2]
    D=D/np.sqrt(np.sum(abs(D)**2,axis=(1,2))[:,None,None]/(n if side==0 else 2))
    W=np.concatenate([D,1j*D])*.5
    N=W+adj(W)
    L=N.reshape(len(N),2,n,2,n)
    H=L.trace(axis1=2,axis2=4)/n if side==0 else L.trace(axis1=1,axis2=3)/2
    T=W@r+r@adj(W)
    T-=np.einsum('aij,ji->a',T,r).real[:,None,None]*r
    J=T.reshape(len(T),2,n,2,n)
    A=J.trace(axis1=2,axis2=4)
    B=J.trace(axis1=1,axis2=3)
    KA=slope(a,A)
    KB=slope(b,B)
    meas=0.
    Luv=np.zeros_like(r,dtype=complex)
    def fi(p,t):
        t=t.reshape(len(t),-1)
        return (t/p.ravel().clip(1.e-18))@t.T
    for p,U in zip(tables(r),[np.eye(2*n),basis(2,n)]):
        t=diag(adj(U)@T@U).reshape(len(T),2,n)
        meas+=fi(p,t)-fi(p.sum(0),t.sum(1))-fi(p.sum(1),t.sum(2))
        V=np.log(p.clip(1.e-18)/np.outer(p.sum(1),p.sum(0)).clip(1.e-18))
        Luv+=(U*V.ravel())@adj(U)
    first=loss(Luv,W,r)
    upper=first-meas-(KB if side==0 else KA)
    skew=cp(a if side==0 else b,H)-cp(r,N)
    TRUE=slope(r,T)-KA-KB-meas
    stat=loss(log(r)-np.kron(log(a),np.eye(n))-np.kron(I2,log(b))-Luv,W,r)
    if not np.allclose(upper-skew+stat,TRUE,atol=3.e-10,rtol=1.e-8):
        raise ArithmeticError(abs(upper-skew+stat-TRUE).max())
    if np.linalg.eigvalsh(skew)[0]<-1.e-10:raise ArithmeticError('skew')
    if detail:
        return T,upper,skew,TRUE,first
    def low(A):
        return float(np.linalg.eigvalsh(A)[0])
    return dict(upper=low(upper),improved=low(upper-skew),exact=low(TRUE),
                local=low(upper[:k,:k]),unitary=low(upper[k:,k:]),first=low(first))
def sample(job):
    row=job
    r,_,_=gibbs(np.array(row['v']),row['n'])
    u={s+j:h for s,i in [('A',0),('B',1)] for j,h in filt(r,i).items()}
    return {**{i:row[i] for i in ('k','n','gap','quant','crossed1','crossed2')},**u}
def report(data):
    for n in (3,4,2):
        a=[r for r in data if r['n']==n]
        for name,g in [('all',a),('cross',[r for r in a if max(r['crossed1'],r['crossed2'])<0]),
                      ('negative',[r for r in a if r['gap']<0])]:
            if not g:continue
            print(name,n,len(g))
            for l in ['first','unitary','local','upper','improved','exact']:
                pp=[min(r[s+l] for s in ['A','B']) for r in g]
                print(l,*[sum(r[s+l]<-1.e-10 for r in g) for s in ['A','B']],sum(x<-1.e-10 for x in pp),
                    'max of minima',max(pp),'k=',g[np.argmax(pp)]['k'])
if __name__=='__main__':
    with ProcessPoolExecutor(4) as ex,open('results/local-filters.jsonl','w') as f:
        for source in ('joint-structured','joint-hessian'):
            d=[json.loads(x) for x in open('results/'+source+'.jsonl')]
            result=list(ex.map(sample,d,chunksize=60))
            for r in result:print(json.dumps(dict(source=source,**r)),file=f)
            print(source,flush=True);report(result)
