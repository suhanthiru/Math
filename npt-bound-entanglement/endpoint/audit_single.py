"""Secondary modular check of the four-copy one-scalar-factor identity.

This uses digit comparisons and the full unsorted 24^5 arrays. No derivative
tables, monomial orbit maps, search or primary verification code are imported.
"""
from audit_tn import tests
from audit_bell import delta,tensor,apply,S,sym,ordinary
import audit_bell
import sys,time
from pathlib import Path
import numpy as np
def audit(path,p):
    t0=time.perf_counter()
    assert p<200000
    data=dict(np.load(path,allow_pickle=False))
    assert tuple(data['a']) in [(54,-27,18,-9,4),(864,-432,252,-126,59,-9),(864,-432,264,-156,86,-9)]
    src,z,s=tests(data,p)
    assert s==1
    A={3:np.zeros((24,)*5,dtype=np.int64)}
    saved=audit_bell.modmat,audit_bell.L
    try:
        audit_bell.modmat=lambda X,p:X%p
        audit_bell.L=['aaab','aaaB','aabA','aaAB']
        for g in range(4):ordinary(src,4,g,A,p)
    finally:
        audit_bell.modmat,audit_bell.L=saved
    H=np.zeros((6,6,6,6,24),dtype=np.int64)
    for key,c in zip(data['eq'],z):
        *idx,i,j=map(int,key)
        P=list(S[i])
        at=P.index(0)
        P[at],P[0]=P[0],0
        assert tuple(P)==S[j]
        H[tuple(idx)+(i,)]+=2*c
        H[tuple(idx)+(j,)]-=c
    R,Q=[delta(d).reshape(24,-1) for d in (3,2)]
    R,Q=R@R.T,Q@Q.T
    X=A[3]
    X+=apply([R[:,:6]]*4+[Q],H%p,p)
    j=S.index((3,1,2,0))
    for i,u in enumerate([1,4,6,4,1]):
        X-=int(data['a'][i])*u*tensor([R[:,j]]*i+[R[:,0]]*(4-i)+[Q[:,j]],p)
    if len(data['a'])==6:
        # Direct alternating determinant on the first three copies.
        b=[i for i,x in enumerate(S) if x[3]==3]
        V=sum((1 if sum(r==v for r,v in enumerate(S[i][:3]))!=1 else -1)*R[:,i] for i in b)
        X-=int(data['a'][5])*tensor([V]+[R[:,0]]*3+[Q[:,0]],p)
    residual=np.count_nonzero(sym(X%p,4,3,p))
    print('file',path,'mod',p,'entries',X.size,'nonzero',residual,'sec',round(time.perf_counter()-t0,2),flush=True)
    assert residual==0
if __name__=='__main__':
    assert __debug__
    path=Path(sys.argv[1] if len(sys.argv)>1 else 'single_strong.npz')
    for p in [10007,104729,131071]:audit(path,p)
