"""Independent modular audit of the L3 identity. Rebuilds both triangles."""
from audit_tn import tests,equalities
from audit_bell import S,ordinary,sym,tensor
from pathlib import Path
import time,sys
import numpy as np
def audit(path,p):
    import audit_bell
    t0=time.perf_counter()
    assert p<200000
    data=dict(np.load(path,allow_pickle=False))
    src,z,s=tests(data,p)
    assert s==1
    A={f:np.zeros((24,)*4,dtype=np.int64) for f in (2,3,4)}
    saved=audit_bell.modmat
    try:
        audit_bell.modmat=lambda X,p:X%p
        for g in range(9):ordinary(src,3,g,A,p)
    finally:
        audit_bell.modmat=saved
    R,Q=equalities(A,data['eq'],z,p)
    j=S.index((3,1,2,0))
    # Independent construction with one site multiplied by 3 before symmetrizing.
    A[3]=(A[3]-4*tensor([R[:,0]]*3+[Q[:,j]],p)
               -tensor([R[:,j]]*3+[Q[:,j]],p)
               -tensor([R[:,0]]*3+[Q[:,0]],p)
               +6*tensor([R[:,j],R[:,0],R[:,0],Q[:,j]],p))%p
    residual=[np.count_nonzero(sym(A[f],3,f,p)) for f in (2,3,4)]
    print('mod',p,'nonzero averaged coefficients',residual,'seconds',round(time.perf_counter()-t0,2),flush=True)
    assert residual==[0,0,0]
if __name__=='__main__':
    assert __debug__
    path=Path(sys.argv[1] if len(sys.argv)>1 else 'first3.npz')
    for p in [10007,104729,131071]:audit(path,p)
