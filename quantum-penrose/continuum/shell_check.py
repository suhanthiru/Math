"""Exact consistency checks for the conditional shell limit."""
from fractions import Fraction as F
from itertools import product

for y,z,dw,ds in product([F(1,3), F(1), F(7,4)], [F(5,4), F(3)], range(-2,3), range(-2,3)):
    s=z*z/(2*y)
    dz=y*ds/z
    assert y/z*dw**2+2*dw*dz == y/z*((dw+ds)**2-ds**2)
    A=y/z**3
    assert A*A == 1/(8*y*s**3)
    # Differentiate A=y/z^3 using dz/ds=y/z.
    Ap=-3*y**2/z**5
    App=15*y**3/z**7
    assert (App/A-(Ap/A)**2)/6 == 1/(4*s*s)
for n in range(1,257):
    d=F(1,n*n)
    assert d*n*(n+1)==1+F(1,n)
    assert sum(2*l+1 for l in range(n+1))==(n+1)**2
print("150 metric and curvature checks, 256 angular examples passed")
