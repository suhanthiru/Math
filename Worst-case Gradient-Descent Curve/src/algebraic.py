"""Small real algebraic arithmetic for independently replayable certificates.

An element is a polynomial in a real root, in increasing order of powers.
A vanishing remainder modulo the supplied polynomial proves equality. A
strict sign is accepted only if it follows by rational interval arithmetic.
Irreducibility is unnecessary for soundness. A generator uses SymPy to
discard irrelevant factors to keep arithmetic small. Replay does not.
"""
from fractions import Fraction as Q
from functools import total_ordering


def trim(v):
    v = list(v)
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)


def plus(u, v, scale=1):
    if len(u) < len(v):
        u = u + (Q(0),)*(len(v)-len(u))
    a = list(u)
    for i,x in enumerate(v):
        a[i] += x*scale
    return trim(a)


def times(u,v):
    if not u or not v:
        return ()
    a = [Q(0)]*(len(u)+len(v)-1)
    for i,x in enumerate(u):
        if x:
            for j,y in enumerate(v):
                if y:
                    a[i+j] += x*y
    return trim(a)


def divide(u,v):
    if not v:
        raise ZeroDivisionError
    q = [Q(0)]*max(0,len(u)-len(v)+1)
    while len(u) >= len(v):
        i = len(u)-len(v)
        q[i] = u[-1]/v[-1]
        u = plus(u,(Q(0),)*i+v,-q[i])
    return trim(q),u


def inverse(u,mod):
    a,b,c,d = mod,u,(),(Q(1),)
    while b:
        q,m = divide(a,b)
        a,b,c,d = b,m,d,plus(c,times(q,d),-1)
    if len(a) != 1:
        raise ZeroDivisionError("not a unit modulo the supplied polynomial")
    return tuple(x/a[0] for x in c)


def horner(f,x):
    z = Q(0)
    for a in reversed(f):
        z = z*x+a
    return z


def interval(f,lo,hi):
    a = b = Q(0)
    for c in reversed(f):
        terms = (a*lo,b*lo,a*hi,b*hi)
        a,b = min(terms)+c,max(terms)+c
    return a,b


class Root:
    def __init__(self, poly, low, high):
        self.poly = trim(Q(c) for c in poly)
        assert len(self.poly) >= 2
        self.lo, self.hi = Q(low),Q(high)
        if horner(self.poly,self.lo) > 0:
            self.poly = tuple(-c for c in self.poly)
        assert self.lo < self.hi
        assert horner(self.poly,self.lo) < 0 < horner(self.poly,self.hi)
        self.z = Element(self,(Q(0),Q(1)))

    def refine(self, steps=20):
        for _ in range(steps):
            m = (self.lo+self.hi)/2
            v = horner(self.poly,m)
            if v < 0:
                self.lo = m
            elif v > 0:
                self.hi = m
            else:
                self.lo = (self.lo+m)/2
                self.hi = (self.hi+m)/2
            assert horner(self.poly,self.lo) < 0 < horner(self.poly,self.hi)

    def encoding(self):
        return dict(poly=list(map(str,self.poly)),low=str(self.lo),high=str(self.hi))


@total_ordering
class Element:
    __slots__ = ('root','v')

    def __init__(self, root, v):
        self.root = root
        self.v = divide(trim(v),root.poly)[1]

    def coerce(self,other):
        if isinstance(other,Element):
            assert self.root is other.root
            return other.v
        return trim((Q(other),))

    def __eq__(self,o):
        return self.v == self.coerce(o)

    def __lt__(self,o):
        vals = plus(self.v,self.coerce(o),-1)
        if not vals:
            return False
        for _ in range(100):
            a,b = interval(vals,self.root.lo,self.root.hi)
            if a > 0 or b < 0:
                return b < 0
            self.root.refine()
        raise ArithmeticError("inconclusive sign, no certificate accepted")

    def __neg__(self):
        return Element(self.root,tuple(-x for x in self.v))

    def __abs__(self):
        return -self if self < 0 else self

    def __add__(self,o):
        return Element(self.root,plus(self.v,self.coerce(o)))

    __radd__ = __add__

    def __sub__(self,o):
        return Element(self.root,plus(self.v,self.coerce(o),-1))

    def __rsub__(self,o):
        return (-self)+o

    def __mul__(self,o):
        return Element(self.root,times(self.v,self.coerce(o)))

    __rmul__ = __mul__

    def __truediv__(self,o):
        if not isinstance(o,Element):
            return Element(self.root,tuple(x/Q(o) for x in self.v))
        return Element(self.root,times(self.v,inverse(self.coerce(o),self.root.poly)))

    def __rtruediv__(self,o):
        return Element(self.root,times(self.coerce(o),inverse(self.v,self.root.poly)))

    def __pow__(self,n):
        if n < 0:
            return (1/self)**(-n)
        z = Element(self.root,(Q(1),))
        b = self
        while n:
            if n%2:
                z = z*b
            n = n//2
            if n:
                b = b*b
        return z

    def __repr__(self):
        return 'Alg('+','.join(map(str,self.v))+')'


def encode(x):
    if isinstance(x,Element):
        if not x.v:
            return "0"
        if len(x.v) == 1:
            return str(x.v[0])
        return list(map(str,x.v))
    return str(x)


def decode(root,v):
    if isinstance(v,str):
        return Q(v)
    return Element(root, tuple(map(Q,v)))


def select_root(poly,lo,hi):
    """Only used for generation. The caller supplies a unique simple root."""
    import sympy as sp
    z = sp.Symbol("z")
    P = sp.Poly(poly,z,domain='QQ')
    assert P.eval(lo)*P.eval(hi) < 0
    for F,_ in P.factor_list()[1]:
        if F.eval(lo)*F.eval(hi) < 0:
            coeffs = [Q(str(c)) for c in reversed(F.all_coeffs())]
            if F.degree() == 1:
                return -coeffs[0]/coeffs[1]
            root = Root(coeffs,lo,hi)
            root.refine(56)
            return root.z
    raise ValueError("no sign-changing factor")
