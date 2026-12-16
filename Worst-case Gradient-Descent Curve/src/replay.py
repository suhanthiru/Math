"""Replay the explicit certificates with Python's standard library only.

No optimization, generation formulas, numerical root finder or SymPy needed.
Usage: python src/replay.py [paths/to/*.json]
"""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from algebraic import Root, decode
from certificate import verify_dual
from target import branches, objective, slack


def replay(path):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    rec = json.loads(Path(path).read_text())
    root = Root(**rec['root']) if rec['root'] else None
    def val(x):
        return decode(root,x)
    n,h,k = rec['n'],val(rec['h']),val(rec['kappa'])
    assert 0 < h < 2 and 0 <= k < 1 and n > 0
    d = val(rec['d'])
    a,c = branches(n,h,k)
    assert d > 0 and d*max(a,c) == 1
    # The raw coefficient check below needs no auxiliary root. Check the
    # reported auxiliary curvatures as a separate consistency condition.
    p0, r0 = 1-k*h, h-1
    p, H = val(rec['p_aux']), val(rec['H_aux'])
    r = H-1
    assert 0 < r < 1 and r < p and p >= p0 and H >= h
    assert (p-p0)*(H-h) == 0
    S = sum(p**(-j) for j in range(1,n+1))
    assert r**n*(1+H*S) == 1 and d == 1+h*S
    expected = {'quadratic','huber'} if p0 > 0 else {'quadratic'}
    assert set(rec['examples']) == expected
    lam = {(i,j):val(w) for i,j,w in rec['multipliers']}
    squares = [(val(c),list(map(val,row))) for c,row in rec['squares']]
    assert len(lam) == len(rec['multipliers'])
    assert all(0 <= i <= n+1 and 0 <= j <= n+1 for i,j in lam)
    assert all(len(row)==n+2 for _,row in squares)
    # Direct comparison of the scalar coefficients implies the identity in
    # every real inner product space, coordinate by coordinate.
    verify_dual(n,h,k,(d,lam,squares))
    max_seen = Q(0)
    for name,raw in rec['examples'].items():
        tau = val(raw['tau']) if raw['tau'] is not None else None
        pts = [tuple(map(val,t)) for t in raw['triples']]
        assert len(pts)==n+1 and pts[0][0] == 1
        assert list(map(val,raw['gram_factor'])) == [Q(1)]+[t[2] for t in pts]
        for i,(x,f,g) in enumerate(pts):
            assert (f,g) == objective(x,k,tau)
            if i:
                assert x == pts[i-1][0]-h*pts[i-1][2]
        assert (name=='quadratic' and tau is None and abs(pts[-1][2])==c) or (
           name=='huber' and tau==a and tau>0 and pts[-1][0]==tau and pts[-1][2]==a)
        max_seen = max(max_seen,abs(pts[-1][2]))
        full = pts+[(Q(0),Q(0),Q(0))]
        assert all(slack(i,j,k)>=0 for i in full for j in full)
        # Complementarity is an extra, independent check on the scaling.
        if abs(pts[-1][2])*d==1:
            for (i,j),w in lam.items():
                assert w*slack(full[i],full[j],k)==0
            gv = [Q(1)]+[h*t[2] for t in pts]
            for _,row in squares:
                assert sum(a*b for a,b in zip(row,gv))==0
    assert max_seen*d==1
    return n,len(lam),len(squares)


if __name__=='__main__':
    files = sys.argv[1:] or sorted(Path("results/certificates").glob("*.json"))
    if not files:
        raise ValueError("No certificates selected")
    for file in files:
        print(Path(file).stem,*replay(file))
    print(len(files),"exact primal/dual pairs passed")
