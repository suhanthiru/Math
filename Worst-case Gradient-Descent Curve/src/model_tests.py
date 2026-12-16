"""Optional exact check of the arrays actually passed to CVXPY.

Use cases where all matrix coefficients are exactly representable binary
fractions. Convert the generated floats to *exact* dyadics. Pull the scaled
PEP back to the original variables and compare every coefficient on every
edge against a third derivation using the lower-curvature shift. No solve.
"""
from fractions import Fraction as Q
import sympy as sp
from pep import data


def exact(x):
    return sp.Rational(*float(x).as_integer_ratio())


def matrix(A):
    return sp.Matrix([[exact(a) for a in row] for row in A])


def check(n, step, curvature):
    h,k = sp.Rational(step),sp.Rational(curvature)
    c = max(abs(1-h),abs(1-k*h))
    E = sp.eye(n+2)
    zero = sp.zeros(n+2,1)
    D = sp.eye(n+1)
    X = [E[:,0]]
    G = [E[:,i+1] for i in range(n+1)]+[zero]
    for i in range(n):
        X.append(X[-1]-h*G[i])
    X.append(zero)
    F = [D[i,:] for i in range(n+1)]+[sp.zeros(1,n+1)]
    Z = [(X[i]-G[i])/((1-k)*c**i) for i in range(n+1)]
    T = sp.Matrix.hstack(E[:,0],*Z).T
    lin = [F[i]/((1-k)*c**(2*i)) for i in range(n+1)]
    quad = [-G[i]*G[i].T/(2*(1-k)*c**(2*i))-k*Z[i]*Z[i].T/2 for i in range(n+1)]
    assert T.det()!=0
    for label in ("raw","scaled"):
        edges,M,A,radius,objective,factor = data(n,float(h),float(k),label)
        assert edges==[(i,j) for i in range(n+2) for j in range(n+2) if i != j]
        B = T if label=="scaled" else E
        assert B.T*matrix(radius)*B==X[0]*X[0].T
        assert B.T*matrix(objective)*B*exact(factor)==G[n]*G[n].T
        for (i,j),m,a in zip(edges,M,A,strict=True):
            raw = B.T*matrix(m)*B
            flow = sp.zeros(1,n+1)
            for z,val in enumerate(a):
                if val:
                    if label=="scaled":
                        raw += exact(val)*quad[z]
                        flow += exact(val)*lin[z]
                    else:
                        flow += exact(val)*F[z]
            mult = (1-k)*c**(2*min(i,j)) if label=="scaled" else 1
            delta, diff = X[i]-X[j],G[i]-G[j]
            shift = diff-k*delta
            ref = -(G[j]*delta.T+delta*G[j].T)-k*delta*delta.T-shift*shift.T/(1-k)
            assert mult*raw==ref, (n,h,k,label,i,j)
            assert mult*flow==2*(F[i]-F[j]), (n,h,k,label,i,j)
    return len(edges)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    settings = [(Q(0),Q(1,2)),(Q(1),Q(0)),(Q(3,2),Q(0)),(Q(1),Q(1,2)),
                (Q(1),Q(3,4)),(Q(3,2),Q(1,2)),(Q(3,2),Q(3,4)),
                (Q(2),Q(1,2)),(Q(2),Q(3,4))]
    horizons = (0,1,2,3,5,7)
    total = sum(check(n,h,k) for h,k in settings for n in horizons)
    print(len(settings)*len(horizons),"cases,",total,"ordered edges in each model.")
    print("Raw and scaled PEP arrays agree exactly after changing coordinates.")
