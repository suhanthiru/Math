"""Second variation of CQC transverse to a parity fixed subspace.
A negative eigenvalue attacks the reflection reduction only.
"""
from parity_cross import *
from scipy.linalg import eigvalsh
L=np.stack([ket(3),unit([0.,1.,1.])],axis=1)
W=np.kron(I2,L)
E=np.kron(I2,unit([0.,1.,-1.])[:,None])
def directions():
    t=np.array([np.outer(u,v.conj()) for u in W.T for v in E.T])
    return np.concatenate([t+adj(t),1j*(t-adj(t))])/np.sqrt(2)
V=directions()
def bkm(A,D):
    a,u=np.linalg.eigh(A)
    q=a[:,None]-a
    g=adj(u)@D@u
    inv=np.divide(np.log(a[:,None])-np.log(a),q,where=np.abs(q)>1.e-7*(a[:,None]+a),out=2./(a[:,None]+a))
    return np.einsum('ijk,mjk,jk->im',g,g.conj(),inv).real
def metric(y):
    a,b=reduce(y)
    F=bkm(y,V)-bkm(b,V[:,:3,:3]+V[:,3:,3:])
    M=F.copy()
    for q in [np.eye(6),basis(2,3)]:
        p=np.diag(adj(q)@y@q).real.reshape(2,3)
        D=(adj(q)@V@q).diagonal(axis1=1,axis2=2).real.reshape(-1,2,3)
        M-=(D.reshape(-1,6)/p.reshape(1,6))@D.reshape(-1,6).T-(D.sum(1)/p.sum(0))@D.sum(1).T
    return M,F
def predict(y,detail=False):
    M,F=metric(y)
    a,u=np.linalg.eigh(M)
    v=np.einsum('i,ijk->jk',u[:,0],V)
    d,b=np.linalg.eigh(y)
    z=(b/d**.5)@adj(b)
    x=v/np.linalg.norm(z@v@z,2)
    m=crossed(y)
    h=gs(y)[0]
    s=min(max(tests(y+t*x)[0]) for t in [.0001,.001,.01,.05,.1,.25,.5,.85,.99])
    if max(m['crossed1'],m['crossed2'],max(h[1:]))<0:valid=True
    else:valid=False
    if detail:
        print('costs',m,'min eigenvalue',a[0], 'positive', d[0], 'reduction',s,'other',h[1:].max())
    return dict(valid=bool(valid),v=a[0],eig=a.tolist(),cost=s,other=h[1:].max(),rho=save_matrix(y),direction=save_matrix(x),**m)
def assemble(a,t,s,r,h,b=0.,c=0.,y=0.):
    D=Z
    F=(2*np.sqrt(2)*X-Z)/3
    M=(np.kron(I2+a*(X+Z)+y*Y,I2)+np.kron(I2,b*Z+c*X)+t*(np.kron(Z,D)+np.kron(X,F))+r*np.kron(Y,Y))/4
    return ((1-h)*W@M@adj(W)+h*E@bloch(s,0.,s)@adj(E))
def random_even(k):
    rng=np.random.default_rng(1819+k)
    for j in range(50):
        a=rng.uniform(.015,.45)
        t=rng.uniform(.02,.45)
        h=(10**rng.uniform(-3.9,-.03) if k%3 else rng.uniform(.1,.85))
        s=np.clip(a-t+rng.normal()*t*.14,-.65,.65)
        v=assemble(a,t,s,rng.normal()*.2 if k%2 else 0.,h,
                      *(rng.normal(size=3)*(min(a,t)*.20 if k%3 else .01)))
        if np.linalg.eigvalsh(v)[0]<1.e-8:continue
        if k%2:
            P=random_vec(rng,(4,4));Q=P@adj(P)
            v=(1-.05*t)*v+.05*t*W@Q@adj(W)/Q.trace()
        g=crossed(v)
        if max(g['crossed1'],g['crossed2'])>0.:continue
        row=predict(v)
        return dict(k=k,**row)
    return None
def check():
    y=assemble(.2,.1,.1,0.,.01)
    a=predict(y,True)
    v=load_matrix(a['direction'])
    h=1.e-3
    if abs((info(y+h*v)['gap']-info(y)['gap'])*2/h**2-a['v']*np.vdot(v,v).real)>1.e-6:raise ArithmeticError('curvature')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--count',type=int,default=800)
    p.add_argument('--workers',type=int,default=4)
    a=p.parse_args();check()
    with open('results/parity-hess.jsonl','w') as f,ProcessPoolExecutor(a.workers) as queue:
        rows=[]
        for t in queue.map(random_even,range(a.count),chunksize=16):
            if t is not None:
                print(json.dumps(t),file=f);rows.append(t)
        for filt in (False,True):
            v=[r for r in rows if r['valid'] or not filt]
            neg=[t for t in v if t['v']<-1.e-8]
            print(len(v),'symmetric, negative curvature',len(neg),'negative tests',sum(t['cost']<-1.e-9 for t in v))
            if len(v):print({k:g for k,g in min(v,key=lambda t:t['cost']).items() if k not in ['rho','direction','eig']})
