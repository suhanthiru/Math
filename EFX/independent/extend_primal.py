"""Independent primal checker for a single uniform-extension certificate.

verify accepts uncompressed JSON bytes, text or a parsed dictionary. The
result is (multiplicities, leaves, type-removal conditions, maximum depth).
The caller must check coverage of multiplicity vectors separately.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd
import json


def triple(v):
    if type(v) is not list or len(v) != 3 or any(type(x) is not int for x in v):
        raise ValueError("expected an integer triple")
    return tuple(v)


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def dot(v, w):
    return v[0]*w[0] + v[1]*w[1] + v[2]*w[2]


@lru_cache(maxsize=32768)
def rays(normals):
    # The nonnegative orthant makes the cone pointed. Every nonzero extreme
    # ray lies on two independent active planes, even on a degenerate cone.
    out = set()
    for (a,b,c), (x,y,z) in combinations(normals, 2):
        r = (b*z-c*y, c*x-a*z, a*y-b*x)
        g = gcd(*r)
        if not g or min(r) < 0 < max(r):
            continue
        ray = tuple(abs(t)//g for t in r)
        if all(dot(ray, h) >= 0 for h in normals):
            out.add(ray)
    return tuple(sorted(out))  # empty means the cone is {0}


@lru_cache(maxsize=262144)
def holds(extremes, d):
    return all(dot(r, d) >= 0 for r in extremes)


def verify(data, ratio, threshold):
    if any(type(x) is not int or x < 1 for x in (ratio, threshold)):
        raise ValueError("ratio and threshold must be positive integers")
    if type(data) is not dict:
        data = json.loads(data, object_pairs_hook=unique)
    if (type(data) is not dict or data.keys() != {"n","m","tree"}
            or type(data["n"]) is not int or data["n"] != 4):
        raise ValueError("bad header")
    m = triple(data["m"])
    if min(m) < 0:
        raise ValueError("negative multiplicity")
    types = range(3)
    extended = {t for t in types if m[t] >= threshold}
    root = ((1,0,0), (0,1,0), (0,0,1)) + tuple(
        tuple(ratio*(k == t) - (k == u) for k in types)
        for t in extended for u in types if u != t)

    @lru_cache(maxsize=32768)
    def targets(bundles):
        if any(min(b) < 0 for b in bundles) or tuple(map(sum, zip(*bundles))) != m:
            raise ValueError("incomplete or negative allocation")
        # Added common copies cancel in the bundle difference. Removals
        # now include every extended type, even if absent at this leaf.
        return [tuple(tuple(own[k]-other[k]+(k == t) for k in types)
                      for j, other in enumerate(bundles) if i != j
                      for t in types if other[t] or t in extended)
                for i, own in enumerate(bundles)]

    leaves = conditions = depth = 0
    stack = [(data["tree"], (root,)*4, 0)]
    while stack:
        node, cones, level = stack.pop()
        if type(node) is not list or not node:
            raise ValueError("invalid node")
        if node[0] == "S" and len(node) == 5:
            _, i, normal, ge, le = node
            if type(i) is not int or not 0 <= i < 4:
                raise ValueError("invalid agent")
            d = triple(normal)
            for child, h in ((le, tuple(-x for x in d)), (ge, d)):
                cut = cones[i] + (h,)
                stack.append((child, cones[:i] + (cut,) + cones[i+1:], level+1))
        elif node[0] == "L" and len(node) == 2 and type(node[1]) is list and len(node[1]) == 4:
            leaves += 1
            depth = max(depth, level)
            for i, row in enumerate(targets(tuple(map(triple, node[1])))):
                extremes = rays(cones[i])
                conditions += len(row)
                for d in row:
                    if not holds(extremes, d):
                        raise ValueError(f"leaf {leaves}, row {i}, target {d} fails on {extremes}")
        else:
            raise ValueError("invalid node arity or tag")
    return m, leaves, conditions, depth
