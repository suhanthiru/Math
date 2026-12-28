"""Full 24^5 arrays and modular tests for positive4.npz.
No sorted monomial substitutions or primary verifier imported.
"""
from audit_tn import tests
from audit_bell import delta,tensor,S,sym,ordinary
import audit_bell
import sys,time
from pathlib import Path
import numpy as np

def audit(path,p):
    t0=time.perf_counter()
    assert p<200000
    data=dict(np.load(path,allow_pickle=False))
    assert int(data.get('margin',1))==(1 if path.name=='positive4.npz' else 1296)
    src,z,s=tests(data,p)
    assert s==1 and len(z)==0
    A={3:np.zeros((24,)*5,dtype=np.int64)}
    saved=audit_bell.modmat,audit_bell.L
    try:
        audit_bell.modmat=lambda X,p:X%p
        audit_bell.L=['aaab','aaaB','aabA','aaAB']
        for g in [0,1,3]:ordinary(src,4,g,A,p)
    finally:
        audit_bell.modmat,audit_bell.L=saved
    R,Q=[delta(d).reshape(24,-1) for d in (3,2)]
    R,Q=R@R.T,Q@Q.T
    X=A[3]
    j=S.index((1,0,2,3))
    h=int(data.get('margin',1))%p
    X-=h*tensor([2*R[:,0]-R[:,j]]*4+[Q[:,j]],p)
    X+=h*tensor([R[:,0]]*4+[2*Q[:,j]-Q[:,0]],p)
    if 'margin' in data:
        H=[a for a in S if a[3]==3]
        V=sum((-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])*R[:,S.index(a)] for a in H)
        L=sum(R[:,S.index(a)] for a in H)
        X+=tensor([V,6*R[:,0]-V,L,L,Q[:,0]],p)
    residual=np.count_nonzero(sym(X%p,4,4,p))
    print('file',path,'mod',p,'entries',X.size,'nonzero',residual,'sec',round(time.perf_counter()-t0,2),flush=True)
    assert residual==0
if __name__=='__main__':
    assert __debug__
    path=Path(sys.argv[1] if len(sys.argv)>1 else 'positive4_plus.npz')
    for p in [10007,104729,131071]:audit(path,p)
