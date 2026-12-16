"""Regenerate the three artifacts and compare with their saved contents.

Uses Node.js and Python 3.10+, with standard libraries only. Also checks
binary upper witnesses by counting images of linear maps, and checks the
line coverage using all 56,448 transformations directly.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def regenerate(program, saved, executable, decoder):
    output = subprocess.check_output([executable, HERE/program], cwd=HERE, text=True)
    data = decoder(output)
    assert data == decoder((HERE/saved).read_text(encoding="utf-8"))
    print(f"{saved} agrees with regenerated data")
    return data


def apply(rows, x):
    return sum((((v & x).bit_count() % 2) << i) for i, v in enumerate(rows))


def rank(rows):
    n = len(rows)
    nr = len({apply(rows,x) for x in range(1<<n)})
    assert nr.bit_count() == 1
    return nr.bit_length()-1


def matrix(x):
    return tuple((x>>(3*i))&7 for i in range(3))


def triple(x):
    return [v<<(3*k) for k in range(3) for v in matrix(x)]


def transpose(x):
    return sum(apply(matrix(x),1<<j)<<(3*j) for j in range(3))


def multiply(x,y):
    columns = matrix(transpose(y))
    return sum(apply(columns,r) << (3*i) for i,r in enumerate(matrix(x)))


def audit(orbits,pencils):
    all_matrices = range(512)
    ranks = [rank(matrix(x)) for x in all_matrices]
    assert Counter(ranks)=={0:1, 1:49, 2:294, 3:168}
    GL = [x for x in all_matrices if ranks[x]==3]
    left = {p:[multiply(p,x) for x in all_matrices] for p in GL}
    spaces = set()
    sizes = []
    for item in pencils:
        a,b,c = item['triple']
        assert a^b == c and 0<a<512 and 0<b<512 and c
        assert item['ranks']==[ranks[x] for x in (a,b,c)]
        orbit = set()
        for x,y in [(a,b),(transpose(a),transpose(b))]:
            right = [(multiply(x,q),multiply(y,q)) for q in GL]
            for p,(u,v) in product(GL,right):
                h,k = left[p][u],left[p][v]
                orbit.add(tuple(sorted((h,k,h^k))))
        assert len(orbit)==item['size'] and not spaces.intersection(orbit)
        sizes.append(len(orbit))
        spaces.update(orbit)
        X = item['X']
        assert len(X)==9 and all(0<=r<512 for r in X)
        costs = [rank(X)]+[rank([r^s for r,s in zip(X,triple(t))]) for t in (a,b)]
        assert costs == item['costs']
        assert sum(costs)==item['value']==max(item['bounds'].values())
    assert len(spaces)==43435
    for n in (2,7):
        assert sorted(sizes)==sorted(o['size'] for o in orbits[n])
    print("Direct group coverage and all binary upper witnesses verified")


if __name__ == '__main__':
    if not __debug__:
        sys.exit("Run without -O")
    orbits = regenerate('orbits.js','orbits.json','node',json.loads)
    pencils = regenerate('pencil.js','pencil.json','node',json.loads)
    regenerate('charzero.py','charzero.jsonl',sys.executable,
               lambda s:[json.loads(line) for line in s.splitlines() if line.strip()])
    audit(orbits,pencils)
