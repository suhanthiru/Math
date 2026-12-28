"""Secondary modular audit of TN3. Opens both triangles of each witness.

Uses the independent digit-comparison implementation in audit_bell.
No functions of integer_tn or the search software are imported.
"""
from audit_bell import S,T,delta,apply,ordinary,sym,tensor
from itertools import combinations_with_replacement,product
from pathlib import Path
import time,sys
import numpy as np


def tests(data,p):
    d=int(data['denom'].item(),16)
    a,b=map(int,data['s'])
    scale=(int(data['base'].item(),16)*b*d)%p
    assert scale!=0
    z=np.array([(b*d*int(x,16))%p for x in data['y']],dtype=np.int64)
    np.add.at(z,data['piv'],[int(x,16)%p for x in data['corr']])
    z=(z%p)*pow(scale,-1,p)%p
    l=0
    out={}
    for i,key in enumerate(data['labels']):
        W=data['W%d'%i]%p
        r=W.shape[1]
        H=np.zeros((r,r),dtype=np.int64)
        for h in range(r):
            H[h,:h+1]=H[:h+1,h]=z[l:l+h+1]
            l+=h+1
        g='G_'+'_'.join(str(int(x)) for x in key)
        out[g]=(out.get(g,0)+(W@H%p)@W.T)%p
    out.update({k:v for k,v in data.items() if k.startswith('J_')})
    return out,z[l:],a*pow(b,-1,p)%p


def equalities(A,tag,z,p):
    sel=list(product((2,3),combinations_with_replacement(range(6),3),range(24)))
    assert len(tag)==len(z)
    D=[delta(n).reshape(24,-1) for n in (3,2)]
    R,Q=[x@x.T for x in D]
    # Generate each retained set from scratch, with the Q-only slot last.
    for f in (2,3):
        H=np.zeros((6,6,6,24),dtype=np.int64)
        for t,i in zip(z,tag):
            h,x,q=sel[i]
            if h==f:H[x+(q,)]+=t
        for j,u,sign in [(3,f,1),(f,f+1,-1)]:
            order=[x for x in range(4) if x!=j]+[j]
            def place(v):
                return S.index(tuple(order[v[order.index(x)]] for x in range(4)))
            maps=[R[:,[place(t+(3,)) for t in T]]]*3+[Q[:,[place(t) for t in S]]]
            A[u]=(A[u]+sign*apply(maps,H,p))%p
    return R,Q


def audit(path,p):
    import audit_bell
    t0=time.perf_counter()
    assert p<200000
    data=dict(np.load(path,allow_pickle=False))
    src,z,s=tests(data,p)
    A={f:np.zeros((24,)*4,dtype=np.int64) for f in (2,3,4)}
    # Supply the assembled modular product in place of a square root.
    saved=audit_bell.modmat
    try:
        audit_bell.modmat=lambda X,p:X%p
        for g in range(9):ordinary(src,3,g,A,p)
    finally:
        audit_bell.modmat=saved
    R,Q=equalities(A,data['eq'],z,p)
    j=S.index((3,1,2,0))
    A[3]=(A[3]-tensor([2*R[:,0]-R[:,j]]*3+[Q[:,j]],p)
           +s*tensor([R[:,0]]*3+[2*Q[:,j]-Q[:,0]],p))%p
    residual=[np.count_nonzero(sym(A[f],3,f,p)) for f in (2,3,4)]
    print('mod',p,'nonzero averaged coefficients',residual,'seconds',round(time.perf_counter()-t0,2),flush=True)
    assert residual==[0,0,0]


if __name__=='__main__':
    path=Path(sys.argv[1] if len(sys.argv)>1 else 'tn3.npz')
    for p in [10007,104729,131071]:audit(path,p)
