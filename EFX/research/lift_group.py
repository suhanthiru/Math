"""Construct a lift using one to three active agents. Exact, exponential.

Run with JSON fields "values" and "old" on standard input. Matrix entries
are nonnegative integers or rational strings. Bundles use zero-based indices.
By default only the sufficient tests are evaluated. Pass --solve to construct.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
import json
import sys


def check(test, reason):
    if not test:
        raise ValueError(reason)


def lift(values, old, solve=False):
    n = len(values)
    check(n and len(old)==n, "number of agents")
    m = len(values[0])
    agents = range(n)
    rows = []
    for row in values:
        check(len(row)==m and all(type(x) in (int,str,Fraction) for x in row),
              "use a rectangular matrix of integers or rational strings")
        v = tuple(x if type(x) is int else Fraction(x) for x in row)
        check(min(v, default=0)>=0, "negative value")
        rows.append(v)
    old = tuple(tuple(b) for b in old)
    used = [a for b in old for a in b]
    check(all(type(a) is int and 0<=a<m for a in used)
          and len(set(used))==len(used), "old inventory")
    pool = tuple(sorted(set(range(m))-set(used)))

    def value(i,b):
        return sum(rows[i][g] for g in b)

    def rho(i,b):
        return value(i,b)-min((rows[i][g] for g in b),default=0)

    floors = [value(i,old[i]) for i in agents]
    check(all(rho(i,b)<=floors[i] for i in agents for b in old),"old EFX0")

    def inside(i,b):
        if not b:
            return True
        low = min(rows[i][g] for g in b)
        expensive = [g for g in pool if rows[i][g]>low]
        return not expensive or rho(i,b)+value(i,expensive)<=floors[i]

    bad = {(i,j) for i in agents for j in agents if not inside(i,old[j])}
    edges = {(i,j) for i in agents for j in agents if i!=j and
             rho(i,old[j]+pool)>floors[i]}
    group = None
    for size in range(1,min(3,n)+1):
        for c in combinations(agents,size):
            if any(j in c and i not in c for i,j in edges):
                continue
            if size>1 and any(i in c and j in c for i,j in bad):
                continue
            group = c
            break
        if group:
            break
    report = dict(group=group, additions=pool, edges=sorted(edges),
                  local_failures=sorted(bad), floors=list(map(str,floors)))
    if not group or not solve:
        return report

    # Assign all additions to this group, leaving other bundles untouched.
    trials = 0
    for tokens in permutations(group):
        for owners in product(group,repeat=len(pool)):
            trials += 1
            ans = list(old)
            for i,t in zip(group,tokens):
                ans[i] = old[t]+tuple(g for g,h in zip(pool,owners) if h==i)
            u = [value(i,ans[i]) for i in agents]
            if any(u[i]<floors[i] for i in agents):
                continue
            if any(rho(i,b)>u[i] for i in agents for b in ans):
                continue
            check(sorted(g for b in ans for g in b)==list(range(m)),"inventory")
            report.update(allocation=ans,utilities=list(map(str,u)),trials=trials)
            return report
    raise ArithmeticError("certified group failed exhaustive search")


if __name__=="__main__":
    check(sys.argv[1:] in ([],["--solve"]), "unknown option")
    data=json.load(sys.stdin,parse_float=str)
    print(json.dumps(lift(data["values"],data["old"],"--solve" in sys.argv),indent=2))
