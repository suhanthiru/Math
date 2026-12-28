"""Secondary ordered-tuple checks of signed4 without the proof program."""
from audit_tn import tests
from audit_bell import S,T,IV,MAT,L,wiring,delta,apply,tensor
from itertools import permutations,product
import numpy as np
from pathlib import Path
import time,sys

def gram(data,A,g,p):
    words=L[g].split()
    n=len(words)
    c=sum(x.isupper() for x in words[0])
    J=[data['J_3_%d_%d'%(c,t)] for t in range(12) if 'J_3_%d_%d'%(c,t) in data]
    indices=np.cumsum([0]+[x.shape[1]**2 for x in J])
    E=np.hstack([np.kron(x,x) for x in J])
    books=[]
    for key,U in data.items():
        if not key.startswith('G_%d_'%g):continue
        d=list(map(int,key.split('_')[2:]))
        dims=[J[i].shape[1] for i in d]
        T=U.reshape(n,len(U)//n,n,len(U)//n)
        region=tuple(slice(indices[i],indices[i+1]) for i in d)
        shape=tuple(v**2 for v in dims)
        i=j=0
        for t,r in zip(np.indices(shape),dims):
            i=i*r+t//r;j=j*r+t%r
        books.append((region,T,i,j))
    for a,u in enumerate(words):
        for b,v in enumerate(words):
            M=delta(3,u,v).reshape(24,-1)@E%p
            B=np.zeros((23,)*4,dtype=np.int64)
            for region,U,i,j in books:B[region]=U[a,i,b,j]
            A[wiring(u,v)[0]]+=apply([M]*4,B,p)

def average(A,f,p):
    A=sum(A.transpose(r) for r in S)%p
    A=(A+A[np.ix_(*([IV]*4))])%p
    if f==2:
        k=S.index((3,2,1,0))
        m=MAT[k,MAT[:,k]]
        A=(A+A[np.ix_(*([m]*4))])%p
    H=[j for j,q in enumerate(S) if all((i<f)==(q[i]<f) for i in range(4))]
    for B in (MAT,MAT.T):
        A=sum(A[np.ix_(*([B[j]]*4))] for j in H)%p
    return A

def audit(file,p):
    t=time.perf_counter()
    data=dict(np.load(file,allow_pickle=False))
    X,z,s=tests(data,p)
    assert s==1 and len(z)==len(data['eq'])
    A={f:np.zeros((24,)*4,dtype=np.int64) for f in (2,3,4)}
    for g in range(9):gram(X,A,g,p)
    D=delta(3).reshape(24,-1)
    R=D@D.T
    for (f,*w),k in zip(data['eq'],z):
        A[f]+=k*tensor([R[:,j] for j in w],p)
    # Work directly with all 16 binary words and the first two slots.
    B=tensor([R[:,0]]*4,p)
    for w in product((0,1),repeat=4):
        f=w.count(0)
        q=w
        if f<2:q=tuple(1-u for u in w);f=4-f
        def at(m):
            base=sorted(range(4),key=q.__getitem__)
            return R[:,S.index(tuple(base.index(m[k]) for k in base))]
        sgn=(-1)**(w[0]+w[1])
        C=tensor([2*at((1,0,2,3))-R[:,0]]*4,p)-B
        a=sum((-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])*at(v+(3,)) for v in T)
        b=sum(at(v+(3,)) for v in T)
        A[f]+=(tensor([a,6*R[:,0]-a,b,b],p)-sgn*1296*C)%p*pow(2,-1,p)%p
    residual=[np.count_nonzero(average(A[f]%p,f,p)) for f in A]
    print('mod',p,'ordered entries',3*24**4,'nonzero',residual,'time',round(time.perf_counter()-t,2),flush=True)
    assert not any(residual)
if __name__=='__main__':
    assert __debug__
    file=Path(sys.argv[1] if len(sys.argv)>1 else 'signed4.npz')
    for p in (10007,104729,131071):audit(file,p)
