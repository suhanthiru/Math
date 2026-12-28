"""Exact integer verification of the three-qutrit first-order conjecture.
Requires integer_tn.py and integer_bell.py, NumPy, python-flint.
"""
from pathlib import Path
import numpy as np
import sys,hashlib
import integer_bell as ib
from integer_bell import log
from integer_tn import coefficients,positive_tests,equations,add
def target(C,den):
    # 4 p + N + H - 2 S1. Sum over sites, with no site multiplicity implicit.
    j=ib.PER.index((3,1,2,0))
    Q=ib.gram(2);A=ib.gram(3)
    add(C,3,ib.product_columns([A[0]]*3+[4*Q[j]+Q[0]]),-den)
    add(C,3,ib.product_columns([A[j]]*3+[Q[j]]),-den)
    for i in range(3):
        B=[A[0]]*3
        B[i]=A[j]
        add(C,3,ib.product_columns(B+[Q[j]]),2*den)
def verify(path):
    data=dict(np.load(path,allow_pickle=False))
    log('file',path,'sha256',hashlib.sha256(path.read_bytes()).hexdigest())
    z,den,u,v=coefficients(data)
    assert u==v==1
    log('denominator bits',den.bit_length())
    C={f:np.zeros(len(ib.orbits(3,f)[1]),dtype=object) for f in (2,3,4)}
    target(C,den)
    R=ib.readbases(data)
    n=positive_tests(C,data,R,z,den)
    equations(C,data['eq'],z[n:])
    log('equalities',len(z)-n)
    for f,y in C.items():
        assert all(type(x)==int for x in y)
        log('family',f,'orbits',len(y),'nonzero',np.count_nonzero(y),'peak bits',max(abs(y)).bit_length())
    assert all(not np.any(t) for t in C.values())
    log('verified 4 ||C||_F^2 + ||C||_1^2 + |Tr C|^2 - 2 S1(C) >= 0')
if __name__=='__main__':
    assert __debug__, 'run without -O'
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('first3.npz'))
