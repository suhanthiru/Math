"""Second verifier for the EFX certificates (checker 2); it shares no code with checker 1.

Standard library only, exact integers / Fractions.  Shares nothing with cert.py or verify_cert.py
except the file format:
    ["S", agent, d, child_ge, child_lt]      split of the agent's region by the plane v . d = 0
    ["L", [bundle_1, ..., bundle_n]]         allocation claimed EFX on the whole box

Claim checked: for every profile v_1..v_n in (R_{>=0}^3)^n there is an allocation of the multiset with
multiplicities m that is EFX in the strong sense (v_i(X_i) >= v_i(X_j) - v_i(g) for EVERY good g of X_j).

PART 1 (proof check, DUAL method; verify_cert.py uses the primal one, extreme rays).
  Region of agent i at a node = {v : a . v >= 0 for all a in N_i}, a list of integer normals.
  Root: N_i = {e1, e2, e3} (closed orthant).  Split (i, d): first child N_i + [d], second child
  N_i + [-d].  Since {d.v >= 0} u {-d.v >= 0} = R^3, the two children cover the parent; only agent i's
  factor changes, so every node's region is a product and the leaves cover the root.
  At a leaf, for each agent i and each EFX condition c . v_i >= 0 (c = X_i - X_j + e_t, t a type
  present in X_j) I exhibit c as a NONNEGATIVE COMBINATION of at most three normals of N_i (exact
  Cramer's rule).  Then c . v = sum lambda_k (a_k . v) >= 0 on the region: no polyhedral theory needed,
  no extreme rays, no assumption that the region is full-dimensional or nonempty.
  Normal lists are kept short by deleting a normal only when it is itself a nonnegative combination
  of the others (which does not change the region); again the easy direction only.
PART 2 (test from the other side).  Random rational profiles, many of them on boundaries (small
  integers, zeros, ties, points placed on split planes).  The tree is descended by the sign of
  v_i . d (both children on a tie) and at every leaf reached the allocation is expanded into the ten
  individual goods and EFX is checked literally, good by good, in Fractions.

Usage: python verify2.py <cert.json> [number_of_random_profiles] [seed]
"""
import json
import random
import sys
import time
from fractions import Fraction
from itertools import combinations

E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def in_cone(c, gens):
    """True only if c = l1*a + l2*b + l3*g with l >= 0 for some three of gens (exact)."""
    if c == (0, 0, 0):
        return True
    for a, b, g in combinations(gens, 3):
        D = det(a, b, g)
        if D == 0:
            continue
        n1, n2, n3 = det(c, b, g), det(a, c, g), det(a, b, c)
        if D < 0:
            n1, n2, n3 = -n1, -n2, -n3
        if n1 >= 0 and n2 >= 0 and n3 >= 0:
            return True
    return False


_add_memo = {}


def add_normal(cons, d):
    """normals of {v in region(cons) : d . v >= 0}, with redundant normals removed (region unchanged)"""
    key = (cons, d)
    r = _add_memo.get(key)
    if r is not None:
        return r
    if in_cone(d, cons):
        r = cons                      # d >= 0 already holds on the whole region
    else:
        cur = list(cons) + [d]
        k = 0
        while k < len(cur) - 1:       # never test the new normal itself
            rest = cur[:k] + cur[k + 1:]
            if in_cone(cur[k], rest):
                cur = rest
            else:
                k += 1
        r = tuple(cur)
    _add_memo[key] = r
    return r


_cond_memo = {}


def holds_on_region(c, cons):
    key = (cons, c)
    r = _cond_memo.get(key)
    if r is None:
        r = in_cone(c, cons)
        _cond_memo[key] = r
    return r


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def read_alloc(node, n, m):
    assert len(node) == 2 and isinstance(node[1], list) and len(node[1]) == n, "bad leaf"
    alloc = []
    for b in node[1]:
        assert isinstance(b, list) and len(b) == 3 and all(is_int(x) and x >= 0 for x in b), "bad bundle"
        alloc.append(tuple(b))
    for t in range(3):
        assert sum(b[t] for b in alloc) == m[t], ("allocation is not a partition of the goods", alloc)
    return alloc


def efx_conditions(alloc, i):
    xi = alloc[i]
    out = []
    for j, xj in enumerate(alloc):
        if j != i:
            for t in range(3):
                if xj[t] > 0:
                    out.append(tuple(xi[s] - xj[s] + (1 if s == t else 0) for s in range(3)))
    return out


def part1(n, m, tree):
    st = {"leaves": 0, "splits": 0, "depth": 0, "maxcoef": 0, "maxnormals": 0, "allocs": set(),
          "redundant_splits": 0, "conds": 0}
    stack = [(tree, tuple(E for _ in range(n)), 0)]
    while stack:
        node, cons, depth = stack.pop()
        st["depth"] = max(st["depth"], depth)
        assert isinstance(node, list) and node, "bad node"
        if node[0] == "S":
            assert len(node) == 5, "split node must have exactly two children"
            i, d = node[1], node[2]
            assert is_int(i) and 0 <= i < n, "bad agent"
            assert isinstance(d, list) and len(d) == 3 and all(is_int(x) for x in d) and any(d), "bad normal"
            d = tuple(d)
            st["maxcoef"] = max(st["maxcoef"], max(abs(x) for x in d))
            st["splits"] += 1
            for child, dd in ((node[3], d), (node[4], (-d[0], -d[1], -d[2]))):
                ci = add_normal(cons[i], dd)
                if ci is cons[i]:
                    st["redundant_splits"] += 1
                st["maxnormals"] = max(st["maxnormals"], len(ci))
                stack.append((child, cons[:i] + (ci,) + cons[i + 1:], depth + 1))
        elif node[0] == "L":
            alloc = read_alloc(node, n, m)
            for i in range(n):
                for c in efx_conditions(alloc, i):
                    st["conds"] += 1
                    assert holds_on_region(c, cons[i]), ("EFX condition NOT certified", alloc, i, c, cons[i])
            st["leaves"] += 1
            st["allocs"].add(tuple(alloc))
        else:
            raise AssertionError("node is neither a split nor a leaf: %r" % (node[0],))
    assert st["leaves"] == st["splits"] + 1
    return st


# ---------------------------------------------------------------- part 2
def literal_efx(V, alloc, m):
    """EFX checked good by good on the expanded instance (goods 0..sum(m)-1, type of each good)."""
    typ = [t for t in range(3) for _ in range(m[t])]
    free = {t: [g for g in range(len(typ)) if typ[g] == t] for t in range(3)}
    bundles = []
    for b in alloc:
        B = []
        for t in range(3):
            for _ in range(b[t]):
                B.append(free[t].pop())
        bundles.append(B)
    assert sorted(g for B in bundles for g in B) == list(range(len(typ)))
    n = len(alloc)
    for i in range(n):
        own = sum((V[i][typ[g]] for g in bundles[i]), Fraction(0))
        for j in range(n):
            if j == i:
                continue
            other = sum((V[i][typ[g]] for g in bundles[j]), Fraction(0))
            for g in bundles[j]:
                if own < other - V[i][typ[g]]:
                    return False
    return True


def leaves_for(V, tree, rng, cap=64):
    """all leaves whose closed region contains the profile (both children on a tie), up to cap"""
    out = []
    stack = [tree]
    ties = 0
    while stack and len(out) < cap:
        node = stack.pop()
        while node[0] == "S":
            i, d = node[1], node[2]
            s = V[i][0] * d[0] + V[i][1] * d[1] + V[i][2] * d[2]
            if s > 0:
                node = node[3]
            elif s < 0:
                node = node[4]
            else:
                ties += 1
                a, b = (node[3], node[4]) if rng.random() < 0.5 else (node[4], node[3])
                stack.append(b)
                node = a
        out.append(node)
    return out, ties


def collect_planes(tree, n):
    planes = [set() for _ in range(n)]
    stack = [tree]
    while stack:
        node = stack.pop()
        if node[0] == "S":
            planes[node[1]].add(tuple(node[2]))
            stack.append(node[3]); stack.append(node[4])
    return [sorted(p) for p in planes]


def random_profile(rng, n, planes):
    kind = rng.random()
    V = []
    for i in range(n):
        if kind < 0.30:                       # small integers: many zeros and ties
            K = rng.choice([1, 2, 3, 4, 6])
            v = [Fraction(rng.randint(0, K)) for _ in range(3)]
        elif kind < 0.55:                     # generic rationals
            v = [Fraction(rng.randint(0, 10 ** 6), rng.randint(1, 10 ** 3)) for _ in range(3)]
        elif kind < 0.80:                     # a point exactly on one or two split planes of the tree
            v = None
            for _ in range(20):
                d = rng.choice(planes[i]) if planes[i] else (1, -1, 0)
                if rng.random() < 0.5 and planes[i]:
                    d2 = rng.choice(planes[i])
                    w = (d[1] * d2[2] - d[2] * d2[1], d[2] * d2[0] - d[0] * d2[2], d[0] * d2[1] - d[1] * d2[0])
                    for s in (1, -1):
                        if all(s * x >= 0 for x in w) and any(w):
                            v = [Fraction(s * x) for x in w]
                else:                          # random nonnegative point with d . v = 0
                    a = [Fraction(rng.randint(0, 50)) for _ in range(3)]
                    b = [Fraction(rng.randint(0, 50)) for _ in range(3)]
                    sa = sum(a[t] * d[t] for t in range(3)); sb = sum(b[t] * d[t] for t in range(3))
                    if sa * sb < 0:
                        v = [a[t] * abs(sb) + b[t] * abs(sa) for t in range(3)]
                    elif sa == 0:
                        v = a
                if v is not None:
                    break
            if v is None:
                v = [Fraction(rng.randint(0, 9)) for _ in range(3)]
        else:                                  # near-identical agents with wide ratios
            base = [Fraction(rng.choice([1, 2, 5, 20, 100, 1000])) for _ in range(3)]
            v = [base[t] + Fraction(rng.randint(-1, 1), rng.choice([1, 2, 7, 1000])) * (base[t] > 1) for t in range(3)]
        V.append(v)
    if kind >= 0.80:                           # make the agents perturbations of agent 0
        V = [[max(Fraction(0), V[0][t] + Fraction(rng.randint(-3, 3), rng.choice([1, 10, 10 ** 4]))) for t in range(3)]
             if i else V[0] for i in range(n)]
    return V


def part2(n, m, tree, count, seed):
    rng = random.Random(seed)
    planes = collect_planes(tree, n)
    st = {"profiles": 0, "leaves_checked": 0, "with_tie": 0, "with_zero": 0, "max_leaves": 0}
    for _ in range(count):
        V = random_profile(rng, n, planes)
        leaves, ties = leaves_for(V, tree, rng)
        assert leaves, "no leaf found"
        for leaf in leaves:
            alloc = read_alloc(leaf, n, m)
            assert literal_efx(V, alloc, m), ("leaf allocation is NOT EFX at a point of its region", V, alloc)
        st["profiles"] += 1
        st["leaves_checked"] += len(leaves)
        st["with_tie"] += ties > 0
        st["with_zero"] += any(x == 0 for v in V for x in v)
        st["max_leaves"] = max(st["max_leaves"], len(leaves))
    return st


def main():
    path = sys.argv[1]
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 20261128
    data = json.load(open(path))
    n, m, tree = data["n"], data["m"], data["tree"]
    assert is_int(n) and n >= 1 and isinstance(m, list) and len(m) == 3 and all(is_int(x) and x >= 0 for x in m)
    assert not data.get("chores", False), "this verifier is for goods"
    t0 = time.time()
    st = part1(n, m, tree)
    t1 = time.time()
    print(f"PART 1 OK  {path}: n={n}, m={m} ({sum(m)} goods): leaves {st['leaves']}, splits {st['splits']}, "
          f"max depth {st['depth']}, distinct allocations {len(st['allocs'])}, EFX conditions certified {st['conds']}, "
          f"largest |coefficient| of a split {st['maxcoef']}, most facets of one region {st['maxnormals']}, "
          f"children equal to the parent {st['redundant_splits']}  [{t1 - t0:.1f}s]", flush=True)
    if count:
        s2 = part2(n, m, tree, count, seed)
        print(f"PART 2 OK  {s2['profiles']} random profiles (seed {seed}), {s2['leaves_checked']} (profile, leaf) pairs "
              f"checked good by good; profiles on a split plane {s2['with_tie']}, with a zero value {s2['with_zero']}, "
              f"most leaves for one profile {s2['max_leaves']}  [{time.time() - t1:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
