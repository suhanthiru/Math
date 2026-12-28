"""Check all four rational bounds and bridge the intervals exactly."""
from integer_ratio import F,verify
from hashlib import sha256
from pathlib import Path


def cover(P,b):
    r,L=P[0]
    assert b>0 and r==F(1,3)
    # A vertex of value <= b must be >= l on any interior minimum.
    l=F(249,1000)
    assert l*l<F(1,16)-b
    assert L>b+(r-l)**2
    for (x,H),(y,K) in zip(P,P[1:]):
        assert x<y and H>b+(y-x)**2 and K>b
    print('Strict lower bound',b,'times sigma_1^2 for 0 <= ratio <=',P[-1][0],flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    P=[]
    for a,r in zip('abcd',map(F,['1/3','187/500','2/5','87/200'])):
        file=Path(__file__).resolve().with_name('ratio-'+a+'.npz')
        print('SHA256',sha256(file.read_bytes()).hexdigest())
        import numpy as np
        with np.load(file,allow_pickle=False) as z:
            assert ('B2' in z.files)==(a in 'cd')
        P.append((r,verify(file,r)))
    cover(P[:2],F(11,1000000))
    cover([P[i] for i in (0,2,3)],F(23,1000000))
