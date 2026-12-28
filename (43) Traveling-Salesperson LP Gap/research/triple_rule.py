"""The real triple rule, measuring probabilities in units of 1/27."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

# After choosing a canonical orientation, apply to (1,z,a,b,(z-1/3)+,
# (z-1/2)+,(z-2/3)+), and divide by 720.
COEFS = {
    "001101": (24, 0, 0, 0, 0, 0, 0),
    "011100": (8, 36, -48, 0, 0, 0, 0),
    "011101": (299, -117, 0, -615, 0, 0, -414),
    "011200": (180, 0, 0, 0, 0, 0, 0),
    "011201": (180, 18, 0, -681, -171, -120, 0),
    "031100": (-28, 0, 0, 0, 0, 0, 0),
    "031101": (260, 0, -576, 0, 0, 0, 0),
    "031200": (68, 0, 0, 0, 0, 0, 0),
    "031201": (0, 0, 102, -186, 0, 0, 0),
    "111100": (24, 0, -720, 0, 0, 0, 0),
    "111101": (24, 0, 0, -432, 0, 0, 0),
    "111111": (24, 0, 0, 0, 0, 0, 0),
    "111201": (0, -56, 136, -728, -168, 0, 0),
    "112200": (-24, 0, 0, 0, 0, 0, 0),
    "112201": (24, 0, 0, 0, 0, 0, 0),
    "112211": (24, 0, 0, 0, 0, 0, 0),
}
SCALE = 207360


@lru_cache(None)
def base(z):
    return max(1-F(8, 5)*z, F(11, 15)-F(4, 5)*z, F(3, 5)*(1-z))


@lru_cache(None)
def special(z):
    return min(1+F(1, 5)*z, F(23, 15)-F(7, 5)*z, F(9, 5)*(1-z))


def bias(z, a):
    b = 1-z-a
    if a > F(1, 2):
        return -(a-F(1, 2)+F(2, 3)*z)
    if b > F(1, 2):
        return b-F(1, 2)+F(2, 3)*z
    return F(2, 3)*(b-a)


@lru_cache(None)
def omitted(z, a, p, role):
    if role == 0:
        return (3-p)*F(1, 2)+bias(z, a)
    if role in (1, 3):
        return base(a) if role == 1 else special(a)
    assert role in (2, 4)
    return 3-p-(base(1-z-a) if role == 2 else special(1-z-a))


def swap(role):
    return (0, 2, 1, 4, 3)[role]


def orientations(a, b, l, v, h, k, c, f, z):
    for i, j in product(range(2), repeat=2):
        A, B = (1-z-a if i else a), (1-z-b if j else b)
        L, H = (swap(l), swap(h)) if i else (l, h)
        V, K = (swap(v), swap(k)) if j else (v, k)
        sign = 1 if i == j else -1
        for word, s, t in [((L, V, H, K, c, f), A, B),
                           ((V, L, K, H, c, f), B, A),
                           ((H, K, L, V, f, c), A, B),
                           ((K, H, V, L, f, c), B, A)]:
            yield word, sign, s, t


@lru_cache(None)
def delta(z, a, b, l, v, h, k, c, f, limit=False):
    rows = list(orientations(a, b, l, v, h, k, c, f, z))
    key = min(row[0] for row in rows)
    name = ''.join(map(str, key))
    if name not in COEFS or (z == 1 and not limit and (l == v == 0 or h == k == 0)):
        return F(0)
    terms = []
    for w, sign, A, B in rows:
        if w == key:
            x = [1, z, A, B] + [max(0, z-t) for t in (F(1, 3), F(1, 2), F(2, 3))]
            terms.append(sign*sum(i*j for i, j in zip(COEFS[name], x)))
    return F(sum(terms), 720*len(terms))


def scaled(val):
    a = val*SCALE
    assert int(a) == a
    return int(a)


@lru_cache(None)
def group(z, a, p, role):
    b = 1-z-a
    r = omitted(z, a, p, role)
    om = tuple(map(scaled, (p, r, 3-p-r)))
    assert min(om) >= 0
    return om, tuple(scaled(3+6*u)+d for u, d in zip((z, a, b), om))


@lru_cache(None)
def matrix(z, a, b, l, v, h, k, c, f, limit=False):
    p = special(z) if c*f else base(z)
    L, V, H, K = (omitted(z, y, p, s) for y, s in [(a, l), (b, v), (a, h), (b, k)])
    R, C = 6*a+p+L+H, 6*b+p+V+K
    M = 12-6*z
    J = (R+C-M*F(1, 2))*F(1, 2)+delta(z, a, b, l, v, h, k, c, f, limit)
    rows = (6*z+2*p, 3-p-K, K, 3-p-H, J, R-J, H, C-J, M-R-C+J)
    out = tuple(map(scaled, rows))
    assert min(out) >= 0 and sum(out) == 18*SCALE
    return out


def neutral(q, r):
    out = tuple((a+b-6*SCALE)//3 for a in q for b in r)
    assert min(out) >= 0 and sum(out) == 18*SCALE
    return out
