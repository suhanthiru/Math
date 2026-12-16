"""Independent verifier for the certificates written by cert.py.  Shares no code with cert.py / efx3.py
(only the Python standard library; exact integers).

A certificate is a binary tree for n agents and multiplicities m = (m1, m2, m3):
  ["S", agent, d, child_ge, child_lt]   split of the agent's region by the plane v . d = 0
  ["L", [bundle_1, ..., bundle_n]]      an allocation claimed EFX on the whole box
Claim certified: for EVERY real valuation profile v_1..v_n >= 0 (not all zero per agent) some allocation
is EFX (strong form: any good may be removed from the envied bundle).  For chores the conditions are the
chore ones.

What is checked.
1. Regions are kept as lists of half-space constraints, NOT as vertex lists taken from the file:
   every agent starts with v >= 0 (three constraints); a split adds  v . d >= 0  on the first child and
   v . (-d) >= 0 on the second (the closed half-space; the two closed halves cover the parent).
2. At a leaf: the allocation is complete (bundles sum to m, entries >= 0), and for every agent i every
   EFX condition  v . c >= 0  of the allocation holds on the whole region of agent i.  This is decided
   exactly: the region is a pointed polyhedral cone in R^3; its extreme rays are among the cross products
   of pairs of constraint normals (and their negatives) that satisfy all constraints; c is nonnegative on
   the cone iff it is nonnegative on those rays.  (If the cone is {0} or lower-dimensional the check is
   only easier and still sound: the rays found span the cone.)
Usage: python verify_cert.py certs/cert_n4_4_3_3.json
"""
import json
import sys
from itertools import combinations

sys.setrecursionlimit(100000)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def extreme_rays(cons):
    """generators of the cone {v : v . c >= 0 for all c in cons} (contains the orthant constraints)"""
    rays = []
    for a, b in combinations(cons, 2):
        r = cross(a, b)
        if r == (0, 0, 0):
            continue
        for s in (1, -1):
            q = (s * r[0], s * r[1], s * r[2])
            if all(dot(q, c) >= 0 for c in cons):
                rays.append(q)
    return rays


def conditions(alloc, i, chores):
    """the linear forms c with  v_i . c >= 0  required by EFX for agent i"""
    out = []
    xi = alloc[i]
    for j, xj in enumerate(alloc):
        if j == i:
            continue
        for t in range(3):
            e = (1 if t == 0 else 0, 1 if t == 1 else 0, 1 if t == 2 else 0)
            if chores:
                if xi[t] > 0:
                    out.append((xj[0] - xi[0] + e[0], xj[1] - xi[1] + e[1], xj[2] - xi[2] + e[2]))
            else:
                if xj[t] > 0:
                    out.append((xi[0] - xj[0] + e[0], xi[1] - xj[1] + e[1], xi[2] - xj[2] + e[2]))
    return out


def main():
    data = json.load(open(sys.argv[1]))
    n, m, tree = data["n"], data["m"], data["tree"]
    chores = bool(data.get("chores", False))
    orth = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    stats = {"leaves": 0, "splits": 0, "max_depth": 0}
    stack = [(tree, [list(orth) for _ in range(n)], 0)]
    while stack:
        node, cons, depth = stack.pop()
        stats["max_depth"] = max(stats["max_depth"], depth)
        if node[0] == "S":
            _, i, d, ge, lt = node
            d = tuple(int(x) for x in d)
            assert 0 <= i < n and d != (0, 0, 0)
            c1 = [list(c) for c in cons]
            c1[i] = cons[i] + [d]
            c2 = [list(c) for c in cons]
            c2[i] = cons[i] + [(-d[0], -d[1], -d[2])]
            stats["splits"] += 1
            stack.append((ge, c1, depth + 1))
            stack.append((lt, c2, depth + 1))
        elif node[0] == "L":
            alloc = [tuple(int(x) for x in b) for b in node[1]]
            assert len(alloc) == n and all(len(b) == 3 and min(b) >= 0 for b in alloc)
            assert all(sum(b[t] for b in alloc) == m[t] for t in range(3)), "allocation is not complete"
            for i in range(n):
                rays = extreme_rays(cons[i])
                for c in conditions(alloc, i, chores):
                    for r in rays:
                        assert dot(r, c) >= 0, ("EFX condition fails on the region", alloc, i, c, r)
            stats["leaves"] += 1
        else:
            raise AssertionError("unfinished node in the certificate")
    print(f"VERIFIED {sys.argv[1]}: {'chores' if chores else 'goods'}, n={n}, m={m}, "
          f"leaves {stats['leaves']}, splits {stats['splits']}, max depth {stats['max_depth']}")


if __name__ == "__main__":
    main()
