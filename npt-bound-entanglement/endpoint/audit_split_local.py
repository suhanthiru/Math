from split_dot5 import grid,Dot,densegram
from scipy.sparse import csr_matrix
from fractions import Fraction as Q
import numpy as np
rng=np.random.default_rng(1749)
def check(A,B,C,e):
    exact=lambda x: np.vectorize(lambda a: Q(float(a)),otypes=[object])(x)
    diff=exact(A)@exact(B)-exact(C)
    assert (diff**2).sum()<=Q(float(e))**2
for w in [1,3,9,32,65,184,399,719]:
    for shift in (-24,0,12):
        A=rng.normal(size=(3,w))*2.**shift
        B=rng.normal(size=(w,3))*2.**(-shift)
        D=Dot(csr_matrix(A))
        check(A,B,*D(B))
        check(A,A.T,*densegram(A))
        H,L=grid(B,D.q)
        check(D.H.toarray(),H,D.H@H,0)
z=Q(113,10**12)
assert 2*z/(1-Q(87,1000))==Q(113,456500000000)
t=Q(499999999,10**9)
m=(1-t)**3*(1-2*t)-(2*t)**4*Q(248,10**12)
assert m>Q(2,10**12)
print('72 rational comparisons passed, margin',float(m))
