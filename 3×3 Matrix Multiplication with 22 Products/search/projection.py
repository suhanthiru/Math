"""Exact certificate that a rank <=22 scheme needs >=2 directions outside S.
Requires Python 3.10+ and ../laderman.json. No numerical libraries or CAS.
All row operations use Python integers or Fraction, in characteristic zero.
"""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = tuple(range(23))
pairs = tuple(combinations(P,2))
triples = tuple(combinations(P,3))

def check(statement):
    if not statement:
        raise ArithmeticError("certificate verification failed")

def load():
    X = json.loads((HERE.parent/"laderman.json").read_text(encoding="utf-8-sig"))
    check(len(X)==23 and all(len(t)==3 and all(len(u)==9 and all(type(z)==int for z in u)
                                                        for u in t) for t in X))
    for i,j,k in product(range(9),repeat=3):
        check(sum(a[i]*b[j]*c[k] for a,b,c in X)==(i%3==j//3 and 3*(i//3)+j%3==k))
    return list(zip(*X))

def sparse(row):
    return {i:z for i,z in enumerate(row) if z}

def exterior(v,r):
    """List nonzero coordinates of a wedge of 2 or 3 vectors, in lex order."""
    if r==2:
        a,b=v
        return sparse(a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(9),2))
    a,b,c=v
    return sparse(a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+
                  a[k]*(b[i]*c[j]-b[j]*c[i]) for i,j,k in combinations(range(9),3))

def minor_rows(a,b,r):
    rows = [{} for _ in range(math.comb(9,r)**2)]
    for col,t in enumerate(combinations(P,r)):
        left = exterior([a[i] for i in t],r)
        right = exterior([b[i] for i in t],r)
        for i,x in left.items():
            for j,y in right.items():
                rows[i*math.comb(9,r)+j][col] = x*y
    return sorted((row for row in rows if row),key=len)

def echelon(rows):
    """Fraction-free elimination over Q. Map leading column to a primitive row."""
    table = {}
    for v in rows:
        v = v.copy()
        while v:
            i = min(v)
            z = v[i]
            if i not in table:
                g = math.gcd(*v.values())*(1 if z>0 else -1)
                table[i] = {k:a//g for k,a in v.items()}
                break
            t = table[i]
            if t[i]!=1:
                v = {k:a*t[i] for k,a in v.items()}
            for k,w in t.items():
                h = v.get(k,0)-z*w
                if h:
                    v[k] = h
                elif k in v:
                    del v[k]
    return table

def forced_zero(table,n):
    """Solve the homogeneous system in terms of independent free coordinates."""
    free = {}
    for i in reversed(range(n)):
        if i not in table:
            free[i] = {i:Fraction(1)}
        else:
            v = {}
            for j,a in table[i].items():
                if j==i: continue
                for k,w in free[j].items():
                    v[k] = v.get(k,0)-w*Fraction(a,table[i][i])
            free[i] = {k:a for k,a in v.items() if a}
    return {i for i in range(n) if not free[i]}

def matchings(incompatible):
    """Enumerate all nonempty H whose induced graph has max degree <= 1.
    Failure is hereditary under extension, hence the pruned traversal is exhaustive.
    """
    def extend(h,matched):
        for j in range(h[-1]+1 if h else 0,23):
            neighbors = [i for i in h if (i,j) in incompatible]
            if len(neighbors)>1 or (neighbors and neighbors[0] in matched):
                continue
            yield h+(j,)
            new = matched.union((neighbors[0],j)) if neighbors else matched
            yield from extend(h+(j,),new)
    return extend((),set())

def verify(a,b,c):
    check(len(echelon(sparse(x*y for x in u for y in v) for u,v in zip(a,b)))==23)
    W2 = echelon(minor_rows(a,b,2))
    check(len(W2)==253)
    W3 = echelon(minor_rows(a,b,3))
    forced = forced_zero(W3,len(triples))
    check((len(W3),len(forced))==(1667,1531))
    incompatible = set(pairs)-{t for k,h in enumerate(triples) if k not in forced for t in combinations(h,2)}
    check(len(incompatible)==133)
    rank = lambda h: len(echelon(sparse(c[i]) for i in h))
    # The small-set bound does not assume the matching condition.
    minimum = [min(rank(h) for h in combinations(P,m)) for m in range(1,6)]
    check(minimum==[1,2,2,3,3])
    visited, survivors = Counter(), Counter()
    for h in matchings(incompatible):
        visited[len(h)]+=1
        r = rank(h)
        if r>len(h)-2:
            continue
        survivors[len(h)]+=1
        check(r==len(h)-2)
        check(any((i,j) in incompatible and rank(set(h)-{i,j})==r for i,j in combinations(h,2)))
    check(survivors==Counter({5:4,6:12,7:12,8:4}))
    print("minor ranks",len(W2),len(W3),"forced triples",len(forced),"incompatible pairs",len(incompatible))
    print("matching subsets by size",dict(sorted(visited.items())))
    print("after rank test, all excluded by final check",dict(sorted(survivors.items())))
    print("minimum rank at sizes 1 through 5",minimum)

def verify_koszul(a,b,c,mode):
    """Verify lower triangular 11-by-11 restrictions for all deficient sextuples."""
    rank = lambda h: len(echelon(sparse(c[i]) for i in h))
    # A rank-three set contains an independent triple since any four have rank >=3.
    # Its closure is the set of all indices whose addition preserves this rank.
    closures = set()
    for h in triples:
        if rank(h)!=3: continue
        flat = tuple(i for i in P if rank(h+(i,))==3)
        check(len(flat)<=6)
        if len(flat)==6: closures.add(flat)
    check(len(closures)==4)
    records = json.loads((HERE/"koszul.json").read_text(encoding="utf-8-sig"))
    for record in records:
        if record["mode"]!=mode: continue
        H = tuple(record["H"])
        check(H in closures)
        closures.remove(H)
        rows = record["rows"]
        check(len(rows)==11 and all(len(r)==27 and all(type(v)==int for v in r) for r in rows))
        p = record["coords"]
        check(len(p)==3 and all(i in range(9) for i in p))
        def skew(v):
            x,y,z=v
            return [[0,z,-y],[-z,0,x],[y,-x,0]]
        def tensor(i,v):
            W=skew(v)
            return [[a[i][s]*b[i][t]*W[k][l] for t in range(9) for l in range(3)]
                    for s in range(9) for k in range(3)]
        def apply(row,M):
            return sparse(sum(x*z for x,z in zip(row,col)) for col in zip(*M))
        terms = [tensor(i,[c[i][j] for j in p]) for i in H]
        fixed = [[sum(col) for col in zip(*block)] for block in zip(*terms)]
        unknown = [tensor(i,v) for i in P if i not in H for v in [(1,0,0),(0,1,0),(0,0,1)]]
        constraints=[]
        for row in rows:
            constraints.extend(apply(row,M) for M in unknown)
            n=len(echelon(constraints))
            constraints.append(apply(row,fixed))
            check(len(echelon(constraints))==n+1)
    check(not closures)
    print("4 maximal rank-three sextuples, all 11-pivot Koszul certificates passed")

if __name__=="__main__":
    X = load()
    for shift,name in enumerate(["AB","BC","CA"]):
        print(name)
        verify(*(X[shift:]+X[:shift]))
        verify_koszul(*(X[shift:]+X[:shift]),shift)
