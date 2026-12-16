"""Third check of the reported maximizing class, by literal S7 expansion."""
import json
from fractions import Fraction as F
from hashlib import sha256
from itertools import permutations, combinations
from pathlib import Path
from math import factorial
from spot import direct,weights,encode,decode,D,C

if not __debug__:
    raise RuntimeError("Assertions required")

raw=Path("../candidate.json").read_bytes()
data=json.loads(raw)
print("candidate",sha256(raw).hexdigest())
h=1073740800
edges=decode(h)
cuts={}
for J,z,k in data["hessian"]:
    cuts.setdefault(J,[]).append((z,k))

def multiplicity(J):
    e=decode(J)
    return len({encode(e,p) for p in permutations(range(6))})
mult={j:multiplicity(j) for j in cuts}

wb=ws=zl=zs=0
for p in permutations(range(7)):
    w=weights[encode(edges,p[:5])][0]
    shifted=w+data["delta"][str(w)]
    ws+=shifted
    wb+=shifted*(frozenset([p[0],p[5],p[6]]) in edges)
    J=encode(edges,p[:6])
    for z,k in cuts.get(J,()):
        zs+=mult[J]*k*sum(z)**2
        zl+=mult[J]*k*2*sum(z[i]*z[j] for i,j in combinations(range(6),2)
                             if frozenset([p[i],p[j],p[6]]) in edges)
grams=direct(h)[:3]
scaled=sum(F(a,D)*(1+F(b,10**12))**2 for a,b in zip(grams,data["shift"],strict=True))
u=F(h.bit_count(),35)+scaled+F(wb,5040*C)-F(zl,5040*10**18)
v=1+F(ws,5040*C)-F(zs,5040*10**18)
print("mask, grams",h,grams)
print("wb, ws, zl, zs",F(wb,48),F(ws,48),zl,zs)
print("ratio",u/v)
assert v>0 and u/v==F(686282206202669043063694223482811147379,1231435606249638957500000000000000000000)
