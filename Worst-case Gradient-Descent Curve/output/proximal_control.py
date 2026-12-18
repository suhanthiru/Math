"""Exact check for the overbroad reading of the proximal GAP corollary.

This is a finite rational control. The density and convolution arguments
are in proximal_scope.md. No numerical optimizer or third-party library.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O")

delta, L, h = Q(1, 3), Q(15), Q(8, 5)
kappa = delta/(1+delta)
p = 1-kappa*h
a = 1+h/p
extrapolated = 1/(2*a*(2+delta*a))     # lambda = R = 1
switch = Q(4, 3)
assert (switch-1)*(1+switch/(1-kappa*switch)) == 1
assert switch < h < 2 and 1/a < h-1
assert (kappa, p, a, extrapolated) == (Q(1,4), Q(3,5), Q(11,3), Q(27,638))

# Finite C^1 function. Its two curvatures follow by differentiation.
b = Q(-1, 88)
def phi(t):
    return (L*t*t - (L-delta)*min(0, t-b)**2)/2

def grad(t):
    return L*t - (L-delta)*min(0, t-b)

def prox(x):
    # Solve x = z + grad(z) exactly on its two affine pieces.
    z = x/(1+L) if x >= (1+L)*b else (x-(L-delta)*b)/(1+delta)
    assert z + grad(z) == x
    return z

s, x = Q(0), Q(1)
u = prox(x)
y = x-h*(x-u)
v = prox(y)
gap = phi(v)-phi(s)
assert grad(s)==0 and (u,y,v)==(Q(1,16),Q(-1,2),Q(-1,4))
assert grad(v)==Q(-1,4) and grad(u)==Q(15,16)
assert gap == Q(9,176)
assert gap-extrapolated==Q(45,5104)>0
assert abs(y-v)==Q(1,4)<max(1/a, abs(1-h))

# Convolution by any even, nonnegative smooth probability density
# supported in [-rho,rho]. On these neighborhoods the pieces are quadratic.
rho = Q(1,176)
assert v + rho < b < s - rho and b < u - rho
worst_smoothed = gap-(L-delta)*rho**2/2
assert worst_smoothed == Q(215,4224)
assert worst_smoothed-extrapolated == Q(1051,122496)>0

# A finite, nonsmooth strongly convex penalty realizing the larger gap
# from the exact one-step analysis, even when the input is in its domain.
tau = Q(9,35)
w0 = Q(0)
assert -tau <= x-w0 <= 1
y2 = x-h*(x-w0)
w1 = (y2+tau)/(1+delta)
assert w1 < 0 and w1 == -tau and y2-w1 == delta*w1-tau
second_gap = delta*w1*w1/2 + max(-tau*w1, w1)
assert second_gap == Q(27,350) > gap
assert abs(y2-w1) <= h-1
# A polynomial check for strict nonattainment across the one-step interval.
# Each identity has degree at most four in A and at most four in h.
# Tensor interpolation proves equality given the following distinct nodes.
count=0
for A in map(Q, range(1,6)):
    for j in range(5):
        h0 = Q(j,2)
        B, C = A+h0, A+1
        c = A-(A-1)*h0
        d = A**2+c
        W = B**2-A*h0**2
        Z = 2*(h0-1)*B**2-C*h0**3
        assert A**4-(A-1)*B*d == c**2
        assert C*c**2-B*d*(h0-1)**2 == -h0*Z
        assert W-h0*c == A*B
        assert B-h0*(h0-1)==A+h0*(2-h0)
        count+=1
print("One-step polynomial grid, exact nodes",count)
print("Outer step",h,"switch",switch,"extrapolation",extrapolated)
print("Everywhere finite C1 gap",gap,"margin",gap-extrapolated)
print("C-infinity gap at least",worst_smoothed,"margin at least",worst_smoothed-extrapolated)
print("Finite nonsmooth gap",second_gap)
print("The residual bound holds for both controls.")
