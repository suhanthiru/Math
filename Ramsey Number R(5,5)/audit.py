"""Independent DIMACS reader. Use with Python 3, no packages, from project root."""
from itertools import combinations
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from hashlib import sha256

def require(p):
    if not p:
        raise ValueError("audit failed")

def audit(n, path):
    g = Path(f"data/s{n-27}.txt").read_text(encoding='ascii').splitlines()
    require(len(g) == n and all(len(s) == n and set(s) <= set("01") for s in g))
    require(all(g[i][i] == '0' for i in range(n)))
    # Number the pairs by sorting on (larger,smaller), no arithmetic index.
    edges = sorted(combinations(range(n), 2),key=lambda e:e[::-1])
    ids = {e:i for i,e in enumerate(edges,1)}
    red = set()
    for i,j in edges:
        require(g[i][j] == g[j][i])
        if g[i][j] == '1':
            red.add(ids[i,j])
    total = 2*comb(n,5)
    violated = []
    with path.open('rt',encoding='ascii') as f:
        require(f.readline().split() == ['p','cnf',str(len(edges)),str(total)])
        for s in combinations(range(n),5):
            expected = [ids[e] for e in combinations(s,2)]
            for sign in (1,-1):
                lits = list(map(int,f.readline().split()))
                require(lits == [sign*v for v in expected]+[0])
                if all((abs(v) in red) != (v>0) for v in lits[:-1]):
                    violated.append((int(sign<0),s))
        require(f.read() == '')
    require(violated == ([] if n == 42 else [(0,(6,12,17,36,42)),(0,(6,12,31,36,42))]))
    print(n, total, sha256(path.read_bytes()).hexdigest(), violated)

if __name__ == '__main__':
    with TemporaryDirectory(dir='.') as tmp:
        for n in (42,43):
            out = Path(tmp)/f'{n}.cnf'
            run(['node','controls.js','dimacs',str(n),out], check=True)
            audit(n,out)
