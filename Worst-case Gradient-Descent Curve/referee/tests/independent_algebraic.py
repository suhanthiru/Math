"""Independent verification by Sturm--Tarski signs and polarization.

No exporter or checker in the original package is imported. All numbers
are rational polynomials in the designated real root. python-flint 0.9.0.
"""
from pathlib import Path
import argparse
import json
from collections import Counter
from itertools import combinations
from flint import fmpq as Q, fmpq_poly as P

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def q(s):
    a, _, b = str(s).partition("/")
    return Q(int(a),int(b or 1))


def changes(vs):
    vs = [x > 0 for x in vs if x != 0]
    return sum(x != y for x,y in zip(vs,vs[1:]))


def query(poly, test, left, right):
    """Sum of signs of test at real zeros of square-free poly in (left,right).
    The Cauchy index of (poly' test)/poly is computed by signed remainders.
    """
    assert left < right and poly(left) and poly(right)
    a,b = poly, (poly.derivative()*test) % poly
    chain = [a]
    while b:
        chain.append(b)
        a,b = b, -(a % b)
    return changes([x(left) for x in chain])-changes([x(right) for x in chain])


class K:
    """Exact arithmetic in the irreducible factor with the selected root."""
    @classmethod
    def reset(cls, data):
        cls.queries = 0
        cls.cache = {}
        if not data:
            cls.mod = P([0,1])
            cls.left,cls.right = Q(-1),Q(1)
            return
        poly = P([q(t) for t in data["poly"]])
        cls.left,cls.right = q(data["low"]),q(data["high"])
        assert poly(cls.left)*poly(cls.right) < 0
        fac = [f for f,_ in poly.factor()[1]]
        counts = [query(f,P([1]),cls.left,cls.right) for f in fac]
        assert sum(counts) == 1 and min(counts) >= 0
        cls.mod = fac[counts.index(1)]
        assert (poly % cls.mod) == 0
        assert cls.mod.gcd(cls.mod.derivative()).degree() == 0

    def __init__(self,x):
        if isinstance(x,P):
            self.poly = x % K.mod
        elif isinstance(x,K):
            self.poly = x.poly
        else:
            self.poly = P([q(i) for i in x] if isinstance(x,list) else [q(x)]) % K.mod

    def __add__(self,o):
        return K(self.poly + K(o).poly)
    __radd__ = __add__

    def __sub__(self,o):
        return K(self.poly - K(o).poly)

    def __rsub__(self,o):
        return K(o) - self

    def __neg__(self):
        return K(-self.poly)

    def __mul__(self,o):
        return K(self.poly * K(o).poly)
    __rmul__ = __mul__

    def inv(self):
        assert self.poly
        g,u,_ = self.poly.xgcd(K.mod)
        assert g == 1 and (self.poly*u) % K.mod == 1
        return K(u)

    def __truediv__(self,o):
        return self*K(o).inv()

    def __rtruediv__(self,o):
        return K(o)*self.inv()

    def __pow__(self,n):
        if n < 0:
            return self.inv()**(-n)
        if n == 0:
            return K(1)
        sq = (self*self)**(n//2)
        return sq*self if n%2 else sq

    def sign(self):
        if not self.poly:
            return 0
        if self.poly.degree()==0:
            return 1 if self.poly[0]>0 else -1
        k = str(self.poly)
        if k not in K.cache:
            v = query(K.mod,self.poly,K.left,K.right)
            assert v in (-1,1)
            K.cache[k] = v
            K.queries += 1
        return K.cache[k]

    def __abs__(self):
        return self if self.sign()>=0 else -self

    def __eq__(self,o):
        return self.poly == K(o).poly

    def __lt__(self,o):
        return (self-o).sign()<0

    def __le__(self,o):
        return (self-o).sign()<=0

    def __gt__(self,o):
        return (self-o).sign()>0

    def __ge__(self,o):
        return (self-o).sign()>=0

    def __repr__(self):
        return f"K({self.poly})"


def raw_q(t,u,k):
    x,f,g = t
    y,l,w = u
    return 2*(f-l-w*(x-y)) - (g-w)**2 - k/(1-k)*(x-y-g+w)**2


def probes(m):
    # Degree-two homogeneous polynomials are determined by these values.
    for i in range(m):
        v = [0]*m
        v[i] = 1
        yield v
    for i,j in combinations(range(m),2):
        v = [0]*m
        v[i] = v[j] = 1
        yield v


def apply_sq(forms,v):
    return sum(a*sum(b*t for b,t in zip(row,v) if t)**2 for a,row in forms)


def verify(path):
    r = json.loads(path.read_bytes())
    K.reset(r["root"])
    n = r["n"]
    m = n+2
    assert n > 0
    h,k,pb,hb,d = [K(r[key]) for key in ("h","kappa","p_aux","H_aux","d")]
    assert 0 < h < 2 and 0 <= k < 1
    p = 1-k*h
    assert hb >= h and pb >= p and pb > hb-1 and 1 < hb < 2
    assert hb == h or pb == p
    assert (hb-1)**n*(1+hb*sum(pb**(-i) for i in range(1,n+1)))==1
    slow = 1/(1+n*h) if k==0 else (k/(k-1+p**(-n)) if p!=0 else K(0))
    osc = abs(1-h)**n
    opt = max(slow,osc)
    assert opt*d == 1
    assert slow*(p**n + h*sum(p**i for i in range(n))) == p**n
    if path.stem.startswith("switch_"):
        assert slow == osc
    weights = [(i,j,K(a)) for i,j,a in r["multipliers"]]
    forms = [(K(a), list(map(K,w))) for a,w in r["squares"]]
    valcoef = [K(0) for _ in range(m)]
    for i,j,a in weights:
        assert 0 <= i < m and 0 <= j < m and i != j and a >= 0
        valcoef[i] += 2*a
        valcoef[j] -= 2*a
    assert all(v == 0 for v in valcoef)
    for a,row in forms:
        assert a>=0 and len(row) == m
    # The primal JSON lists raw gradients, but the stored square vectors
    # use unit steps for the rescaled objective h*f. Convert here, then
    # evaluate the entire identity on the unscaled basis (x0,g0,...,gN).
    forms = [(a/h, [w[0]]+[h*z for z in w[1:]]) for a,w in forms]
    assert d == 1+h*sum(pb**(-i) for i in range(1,n+1))
    assert len(set((i,j) for i,j,a in weights))==len(weights)
    names = set(r["examples"])
    assert names == ({"quadratic","huber"} if p>0 else {"quadratic"})
    slacks = 0
    for name,ex in r["examples"].items():
        tau = None if name=="quadratic" else slow
        assert (ex["tau"] is None if tau is None else K(ex["tau"])==tau)
        x = K(1)
        points = []
        for _ in range(n+1):
            if tau is None or abs(x)<=tau:
                f,g = x*x/2,x
            else:
                f = k*x*x/2 + (1-k)*(abs(x)*tau - tau*tau/2)
                g = k*x + (1-k)*tau*(1 if x>0 else -1)
            points.append((x,f,g))
            x -= h*g
        assert points == [tuple(map(K,t)) for t in ex["triples"]]
        basis = [K(1)]+[t[2] for t in points]
        assert basis == list(map(K,ex["gram_factor"]))
        assert abs(g) == (osc if tau is None else slow)
        points.append((K(0),K(0),K(0)))
        slack = [[raw_q(t,u,k) for u in points] for t in points]
        slacks += m*m
        assert all(x>=0 for row in slack for x in row)
        if abs(g)==opt:
            assert all(a*slack[i][j]==0 for i,j,a in weights)
            assert apply_sq(forms,basis)==0
    for v in probes(m):
        x = K(v[0])
        points = []
        for component in v[1:]:
            points.append((x,K(0),K(component)))
            x -= h*component
        points.append((K(0),K(0),K(0)))
        rhs = sum(a*raw_q(points[i],points[j],k) for i,j,a in weights)+apply_sq(forms,v)
        assert rhs == v[0]**2 - (d*v[-1])**2, (path.name,v,rhs)
    return dict(n=n,degree=K.mod.degree(),nonconstant_sign_tests=K.queries,
                multipliers=len(weights),squares=len(forms),primal_slacks=slacks,
                quadratic_probes=m*(m+1)//2,tie=(slow==osc))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("base", type=Path)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    folder = args.base/"results"/"certificates"
    files = sorted(folder.glob("*.json"))
    assert len(files)==33
    details = {}
    for path in files:
        details[path.stem] = verify(path)
        print(path.stem,details[path.stem]["degree"],"passed",flush=True)
    totals = {key:sum(row[key] for row in details.values())
              for key in ("nonconstant_sign_tests","multipliers","squares",
                          "primal_slacks","quadratic_probes","tie")}
    totals["degrees"] = Counter(r["degree"] for r in details.values())
    print(totals)
    if args.out:
        args.out.write_text(json.dumps(dict(totals=totals,details=details),
                                       indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
