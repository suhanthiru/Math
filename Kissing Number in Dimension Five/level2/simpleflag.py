"""One square separating a table from actual counts. No harmonic kernel used."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from math import comb
import numpy as np
import sys

def sign(u,v):
    def mid(t):return -45/64<=t<999/2000
    def near(t):return t>=999/2000
    return int(mid(u) and near(v))-int(near(u) and mid(v))
def test(file):
    with np.load(file,allow_pickle=False) as z:
        X=z['x4'];W=z['w']
        if z['N'].item()!=43 or X.dtype!=np.float64 or W.dtype!=np.float64:raise ValueError('input')
    if not np.all(X*128==np.rint(X*128)):raise ValueError('non-grid values')
    # On this grid 999/2000 is in the open gap (63/128,1/2).
    s=0
    n=sum(map(Q.from_float,W))
    for w,row in zip(W,X,strict=True):
        a,b,c,d,e,f=row
        q=0
        # Each record gives the root angle and the two pairs of heights.
        for t,u,v,l,r in ((a,b,d,c,e),(b,a,d,c,f),(c,a,e,b,f),
                          (d,a,b,e,f),(e,a,c,d,f),(f,b,c,d,e)):
            if not -5/16<=t< -17/64:continue
            h=sign(u,v);g=sign(l,r)
            # Recover the two-site and one-site moments by Mobius inversion.
            q+=41*(h*h+g*g)+2*comb(41,2)*((h+g)**2-h*h-g*g)
        s+=Q.from_float(w)*q
    z=s/(12*n)
    print('expectation',z,float(z))
    if z!=Q(-355489809742388530888621,426846128650592970110655):raise ValueError('value mismatch')
    print('PASS strict violation at the height bin [-5/16,-17/64)')
if __name__=='__main__':test(sys.argv[1])
