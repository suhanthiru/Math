"""Explicit nonnegative history weights and a sum-of-squares dual.

Use unit-step coordinates F = h f, g = h grad f for L = 1. Smoothness
is h, strong convexity is m. Vectors in a square are coefficient rows
in the ordered basis (x0,g0,...,gn). All operations are exact over
Fraction or over the algebraic number field used by exact.py.
"""
from fractions import Fraction as Q


def history(n, p, r, balanced=True):
    """Certificate parameters p=1-m and r=H-1, possibly with m negative."""
    H, b = 1+r, p+r
    assert 0 < r < 1 and p > r and n >= 1
    S = [Q(0)]
    for j in range(n):
        S.append((1+S[-1])/p)
    a = [1+H*s for s in S]
    t = [r**(-j) for j in range(n+1)]
    assert all(a[j] > t[j] for j in range(1,n))
    if balanced:
        assert a[n] == t[n]
    A, C, B, D = [Q(0), Q(1)], [Q(0)], [None], [None]
    for j in range(1,n+1):
        if j > 1:
            A.append(A[-1]*(a[j-1]+t[j-1])*(1+t[j])/((1+t[j-1])*(a[j-1]-t[j-1])))
        C.append(A[j]*(a[j]-1)/(1+t[j]))
        D.append(b*(t[j]**2-1)/(2*H*A[j]))
        B.append(D[j]*(a[j]-1)/(t[j]-1))
        assert A[j] > A[j-1] and C[j] > C[j-1]
        assert A[j]*B[j]-C[j]*D[j] == b*S[j]
        assert A[j]*D[j] == b*(t[j]**2-1)/(2*H)
        assert p*C[j]-r*A[j] == A[j-1]+C[j-1]
        if j > 1:
            assert B[j-1]-D[j-1] == p*B[j]+r*D[j]
            assert B[j-1] > B[j] and D[j-1] > D[j]
    B.append(Q(0))
    D.append(Q(0))
    if balanced:
        assert B[n] == D[n]
    lam = {}
    for i in range(n):
        for j in range(i+1,n+1):
            lam[i,j] = (A[i+1]-A[i])*(B[j]-B[j+1])
            lam[j,i] = (C[i+1]-C[i])*(D[j]-D[j+1])
    assert all(w > 0 for w in lam.values())
    return lam, S, A, C, B, D


def basis(n):
    d = n+2
    x = [[Q(i==0) for i in range(d)]]
    g = [[Q(i==j+1) for i in range(d)] for j in range(n+1)]
    for i in range(n):
        x.append([a-b for a,b in zip(x[-1],g[i])])
    x.append([Q(0)]*d)  # star index n+1
    g.append([Q(0)]*d)
    return x,g


def make_dual(n, h, k, p, H):
    """Construct a dual in the *original* interpolation inequalities.

    p >= 1-h*k and H >= h are balanced with (p-1+h*k)*(H-h)=0.
    The output certifies h||x0||² - d²/h ||gn||², d=1+h*S_n(p).
    """
    m, u = h*k, 1-p
    b, B = h-u, H-u
    assert 0 <= m < h and u <= m and H >= h and (m-u)*(H-h) == 0
    weights,S,*_ = history(n,p,H-1)
    x,g = basis(n)
    star = n+1
    lam, squares = {}, []

    def square(c, vec):
        if c != 0:
            assert c > 0
            squares.append((c, vec))

    def add(i,j,c,lower=m,upper=h):
        """Convert a relaxed interpolation inequality to the original one."""
        if c == 0:
            return
        assert c > 0 and lower <= m and upper >= h
        lam[i,j] = lam.get((i,j),Q(0))+c
        dx = [z-w for z,w in zip(x[i],x[j])]
        dg = [z-w for z,w in zip(g[i],g[j])]
        if lower != m:
            square(c*(m-lower)/((h-m)*(h-lower)),[h*z-w for z,w in zip(dx,dg)])
        if upper != h:
            square(c*(upper-h)/((h-lower)*(upper-lower)),[w-lower*z for z,w in zip(dx,dg)])

    # Telescope the distance to the minimizer.
    for i in range(n):
        add(star,i,b*p**(-i-1),u)
    # History at the auxiliary switch.
    for (i,j),w in weights.items():
        add(i,j,w*b/B,u,H)
    # Difference between the two upper curvatures.
    if H > h:
        for j in range(1,n+1):
            c = (H-h)/B * p**(-j)*S[j]
            add(j-1,j,c*p)
            add(j,j-1,c*p)
            square(c*(p-(h-1))/b, [p*z-w for z,w in zip(g[j-1],g[j])])
    # Terminal estimates must use the actual nonnegative lower curvature.
    add(star,n,p**(-n))
    add(n,star,p**(-n)+b*S[n])
    v = [z-w/h for z,w in zip(x[n],g[n])]
    square(h*p**(-n)*(1+2*m/(h-m))+b*S[n]*m*h/(h-m),v)
    return 1+h*S[n],lam,squares


def zeros(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def add_form(M,c,x,y):
    """Add c <x,y> represented by its symmetric Gram coefficient matrix."""
    for i,a in enumerate(x):
        if a == 0:
            continue
        for j,b in enumerate(y):
            if b != 0:
                z = c*a*b/2
                M[i][j] += z
                M[j][i] += z


def expand(n,h,m,lam):
    """Direct THG formula. No use of the history recurrences in this check."""
    x,g = basis(n)
    fv, M = [Q(0)]*(n+2), zeros(n+2)
    for (i,j),w in lam.items():
        assert i != j and w >= 0
        fv[i] += 2*w
        fv[j] -= 2*w
        dx = [z-v for z,v in zip(x[i],x[j])]
        dg = [z-v for z,v in zip(g[i],g[j])]
        # Expanded interpolation term, a different expression from the one
        # used to derive the certificate.
        add_form(M,-2*w,g[j],dx)
        add_form(M,-w/(h-m),dg,dg)
        add_form(M,2*w*m/(h-m),dg,dx)
        add_form(M,-w*m*h/(h-m),dx,dx)
    return fv,M


def verify_dual(n,h,k,dual):
    """Compare every coefficient exactly and certify PSD by factoring as squares."""
    d,lam,squares = dual
    fv,M = expand(n,h,h*k,lam)
    assert all(v == 0 for v in fv)
    for c,row in squares:
        assert c > 0
        add_form(M,c,row,row)
    M[0][0] -= h
    M[n+1][n+1] += d*d/h
    assert all(v == 0 for row in M for v in row)


def check_open_end(n,p,r):
    """Verify the pre-balance identity, including its signed boundary term.

    Allows all-rational tests at arbitrarily long odd horizons without
    computing an algebraic root. This identity alone is not a bound.
    """
    lam,S,A,C,B,D = history(n,p,r,balanced=False)
    h,b = 1+r,p+r
    fv,M = expand(n,h,1-p,lam)
    for i in range(n):
        assert fv[i] == 2*b*p**(-i-1)
        M[i+1][i+1] += r*p**(-i-1)
    assert fv[n] == -2*b*S[n] and fv[-1] == 0
    M[n+1][n+1] -= S[n]-(r**(-2*n)-1)/h
    _,g = basis(n)
    Z = [Q(0)]*(n+2)
    for j in range(1,n+1):
        Z[j] += r*A[j]
        Z[j+1] += A[j]
    add_form(M,2*(B[n]-D[n])/b,Z,g[n])
    assert all(v == 0 for row in M for v in row)
