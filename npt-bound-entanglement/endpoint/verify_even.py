"""Exact P2 remainder for all complex rank-two four-qutrit matrices."""
from pathlib import Path
from fractions import Fraction as F
from verify_single import verify
COEF=(864,-432,264,-156,86,-9)
def goal():
    # S_i coefficients for q + P2 / 2, then the coefficient of
    # the mean unnormalized alternator (3 D(V) / 2) when p = 1/2.
    y=[F(-1,2)**j for j in range(5)]
    for i,w in enumerate([0,0,F(1,9),F(-1,9),F(2,27)]):y[i]+=w*F(1,2)
    y.append(-F(1,32)*F(1,2)/F(3,2))
    assert all(864*u==v for u,v in zip(y,COEF))
    print('target 864*(q + P2/2 - p*D(V)/32) at p=1/2',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    goal()
    verify(Path(__file__).with_name('even4.npz'),expected=COEF)
