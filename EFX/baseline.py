"""Exact EFX0 baseline, AFM exhibits, and a named region replay.

All goods and agents are zero-indexed. A profile is an agent-by-good matrix,
an allocation a list of bundles of good indices. A Fraction, int or decimal/
rational string is accepted. In particular, floats are not silently rounded.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def rational(x):
    if type(x) not in (int, str, Fraction):
        raise TypeError("Use ints, rational strings or Fraction objects")
    r = Fraction(x)
    if r < 0:
        raise ValueError("Negative good value")
    return r


def profile(v):
    rows = tuple(tuple(map(rational, r)) for r in v)
    if not rows or any(len(r) != len(rows[0]) for r in rows):
        raise ValueError("Require rectangular profile of at least one agent")
    return rows


def allocation(a, n, m):
    bundles = tuple(tuple(b) for b in a)
    goods = [g for b in bundles for g in b]
    if (len(bundles) != n or any(type(g) is not int for g in goods)
            or sorted(goods) != list(range(m))):
        raise ValueError("Require a complete partition, with one bundle per agent")
    return bundles


def margins(v, a):
    """All (i,j,g) -> own minus trimmed target, including trivial i=j."""
    rows = profile(v)
    bundles = allocation(a, len(rows), len(rows[0]))
    result = {}
    for i, row in enumerate(rows):
        own = sum((row[g] for g in bundles[i]), Fraction())
        for j, bundle in enumerate(bundles):
            for g in bundle:
                trimmed = sum((row[h] for h in bundle if h != g), Fraction())
                result[i, j, g] = own - trimmed
    return result


def is_efx0(v, a):
    return all(d >= 0 for d in margins(v, a).values())


def lift_favorites(v, favorites, residual):
    """Lift a complete EFX0 residual. Use original indices, including in residual."""
    rows = profile(v)
    n, m = len(rows), len(rows[0])
    f = tuple(favorites)
    if (len(f) != n or any(type(g) is not int or not 0 <= g < m for g in f)
            or len(set(f)) != n or any(row[g] != max(row) for row, g in zip(rows, f))):
        raise ValueError("Need a matching of favorites")
    residual = tuple(tuple(b) for b in residual)
    if len(residual) != n:
        raise ValueError("Wrong number of residual bundles")
    lifted = allocation([(g, *b) for g, b in zip(f, residual)], n, m)
    rest = [g for g in range(m) if g not in f]
    index = {g: k for k, g in enumerate(rest)}
    if not is_efx0([[r[g] for g in rest] for r in rows],
                   [[index[g] for g in b] for b in residual]):
        raise ValueError("Residual is not EFX0")
    require(is_efx0(rows, lifted), "Favorite lift failed")
    return lifted


def paired_allocation(v):
    """Return a verified EFX0 allocation from the paired cover, or None outside it.

    Input: four rows of 7--10 exact nonnegative good values. Return tuples use
    original agent and good indices. Every tie is eligible when finding a map.
    """
    from itertools import combinations, permutations
    from pathlib import Path
    import json
    rows = profile(v)
    m = len(rows[0])
    if len(rows) != 4 or not 7 <= m <= 10:
        raise ValueError("The paired region requires four agents and 7--10 goods")
    # Sorting gives the two required values, including ties at either rank.
    choices = []
    for row in rows:
        top, second = sorted(row, reverse=True)[:2]
        choices.append([(g, h) for g, h in permutations(range(m), 2)
                        if row[g] == top and row[h] == second])
    for i, j in combinations(range(4), 2):
        k, ell = [u for u in range(4) if u not in (i, j)]
        for (x, a), (y, b) in product(choices[i], choices[j]):
            if x != y or a == b:
                continue
            for (c, d), (e, f) in product(choices[k], choices[ell]):
                used = {x, a, b, c, d, e, f}
                if len(used) != 7:
                    continue
                leftovers = [g for g in range(10) if g not in used]
                goods = [x, a, leftovers[0], leftovers[1], f, d, b, c, e, leftovers[2]]
                agents = [i, j, k, ell]
                cover_file = Path(__file__).with_name("baseline") / "tenpaired.json"
                for owners in json.loads(cover_file.read_text(encoding="utf-8")):
                    answer = [[] for _ in range(4)]
                    for h, g in enumerate(goods):
                        if g < m:  # Drop an appended zero dummy when m < 10.
                            answer[agents[int(owners[h])]].append(g)
                    if is_efx0(rows, answer):
                        return allocation(answer, 4, m)
                raise RuntimeError("Matched region but found no EFX0 allocation in the cover")
    return None


def paired_controls():
    # A nontrivial relabeling and a case with many choices among ties.
    for m in range(7, 11):
        for rows in ([[1] * m] * 4, [[0] * m] * 4,
                     [[90, 80, 1, 1, 1, 1, 1] + [1] * (m-7),
                      [1, 1, 1, 1, 1, 30, 10] + [1] * (m-7),
                      [1, 1, 1, 1, 30, 40, 1] + [1] * (m-7),
                      [1, 1, 40, 30, 1, 1, 1] + [1] * (m-7)]):
            result = paired_allocation(rows)
            require(result is not None and is_efx0(rows, result), "Paired lookup failed")
    # All agents have a strict common favorite. No labeling meets this theorem.
    require(paired_allocation([[1, 10] + [1]*8] * 4) is None, "Outside paired region")
    # A counterexample to using the *fixed* 170 allocations without assumptions.
    # All choices put good 1 with another good, although its value is dominant.
    import json
    from pathlib import Path
    cover = json.loads((Path(__file__).with_name("baseline") / "tenpaired.json").read_text())
    for owners in cover:
        a = [[g for g, o in enumerate(owners) if int(o) == i] for i in range(4)]
        require(not is_efx0([[1, 10] + [1]*8] * 4, a), "Unrestricted control failed")
    print("Paired lookup passed at m=7..10, with relabeling, ties and negative control")


def controls():
    # Empty targets have no removal inequalities. Removing a zero can matter.
    v = [[0, "1/3"], [0, 0], [0, 0], [0, 0]]
    a = [[], [0, 1], [], []]
    d = margins(v, a)
    require(len(d) == 8 and {j for i, j, g in d} == {1}, "empty target")
    require({k: x for k, x in d.items() if x < 0} == {(0, 1, 0): Fraction(-1, 3)},
            "removing a zero must count")
    require(not is_efx0(v, a), "strong convention")
    require(is_efx0([[]] * 4, [[]] * 4), "empty universe")
    require(is_efx0([[0] * 3] * 4, [[], [], [], [0, 1, 2]]), "zero row")
    require(is_efx0([["1/3"] * 5] * 4, [[0], [1], [2], [3, 4]]), "tie")
    # Exact comparison beyond binary64 precision
    tiny = [["1", "1000000000000000001/1000000000000000000", 0], [0] * 3]
    require(margins(tiny, [[0], [1, 2]])[0, 1, 2] == Fraction(-1, 10**18), "roundoff")
    # Agent 0 must receive its second listed maximum to leave agent 1 its only one.
    w = [[8, 8, 3, 3, 2, 2], [9, 1, 1, 1, 0, 0],
         [0, 1, 2, 2, 1, 1], [0] * 6]
    lift_favorites(w, [1, 0, 2, 3], [[], [4], [], [5]])
    lift_favorites([[1] * 4] * 4, range(4), [[]] * 4)
    # Malformed partitions, invalid input and invalid reduction premises.
    invalid = [
        lambda: margins(v, [[0], [0], [], []]),
        lambda: margins(v, [[0], [], [], []]),
        lambda: margins(v, [[0, 1]]),
        lambda: margins([[-1]], [[0]]),
        lambda: margins([[0.5]], [[0]]),
        lambda: margins([[1], []], [[0], []]),
        lambda: lift_favorites(w, [0, 0, 2, 3], [[], [4], [], [5]]),
        lambda: lift_favorites(w, [0, 1, 2, 3], [[], [4], [], [5]]),
        lambda: lift_favorites(w, [1, 0, 2, 3], [[], [4, 5], [], []]),
    ]
    for operation in invalid:
        try:
            operation()
        except (TypeError, ValueError):
            continue
        raise AssertionError("Malformed input accepted")
    print("Exact checker controls passed, including invalid partitions and favorite lifts")


def exhibits():
    # AFM v1 section 7. Identical rows with denominator 10000, cleared exactly.
    # Assign goods by unrestricted owner maps, with no symmetry reduction.
    for name, w, expected in [
        ("A", (9200, 120, 100, 99, 98, 97, 96, 95, 95), {1: 1680}),
        ("B", (1200, 1110, 1099, 1099, 1099, 1099, 1098, 1098, 1098), {2: 5544}),
    ]:
        require(sum(w) == 10000 and tuple(sorted(w, reverse=True)) == w, "AFM input")
        v = [[Fraction(x, 10000) for x in w]] * 4
        hist = Counter()
        tested = 0
        for owners in product(range(4), repeat=9):
            tested += 1
            sums = [0] * 4
            for g, j in enumerate(owners):
                sums[j] += w[g]
            # Per-removal comparison for each agent in integer units.
            good = True
            for g, j in enumerate(owners):
                target = sums[j] - w[g]
                for own in sums:
                    if own < target:
                        good = False
            if good or tested % 1024 == 0:
                bundles = [[g for g, j in enumerate(owners) if j == i] for i in range(4)]
                require(good == is_efx0(v, bundles), "Integer/rational disagreement")
            if good:
                hist[owners.count(owners[0])] += 1
        require(tested == 4**9 and hist == expected, "Exhibit mismatch")
        print(f"AFM §7 {name}: {tested} tested, {sum(hist.values())} EFX0, "
              f"counts by top bundle size {dict(hist)}")


def covers(m):
    """Two candidate allocations for the named AFM sub and its 10-good extension."""
    if m not in (9, 10):
        raise ValueError(m)
    tail = [[7, 5, 3], [8, 4] + ([9] if m == 10 else [])]
    return [allocation([*head, *tail], 4, m)
            for head in ([[1, 2], [0, 6]], [[0], [6, 1, 2]])]


def replay(m, smt, name):
    # AFM §4 sub b=(0,7,8), s=(6,5,4), agent 1's third favorite 1.
    # Weak sorted prefixes, with index 9 unpinned for agents 1,2,3 if present.
    agents = range(4)
    v = [[smt.Real(f"v{i}_{g}") for g in range(m)] for i in agents]
    s = smt.SolverFor("QF_LRA")
    for row, prefix in zip(v, [tuple(range(m)), (0, 6, 1), (7, 5), (8, 4)]):
        for x in row:
            s.add(x >= 0)
        s.add(sum(row) == 1)
        for k, g in enumerate(prefix):
            for h in range(m):
                if h not in prefix[:k+1]:
                    s.add(row[g] >= row[h])
    clauses = []
    for a in covers(m):
        # No disjunct pruning, no C0 canonicalization, no strict ranking.
        fail = [sum(v[i][h] for h in a[i]) < sum(v[i][h] for h in a[j] if h != g)
                for i in agents for j in agents if j != i for g in a[j]]
        require(len(fail) == 3 * m, "Missing removal")
        clauses.append(smt.Or(*fail))
    split = v[0][1] + v[0][2] >= v[0][0]
    # Both subregions must be feasible and neither allocation works alone.
    for k, branch in enumerate([split, smt.Not(split)]):
        s.push()
        s.add(branch)
        s.add(clauses[1-k])
        require(s.check() == smt.sat, "Negative control failed")
        s.pop()
        s.push()
        s.add(branch)
        s.add(clauses[k])
        require(s.check() == smt.unsat, "Split allocation not certified")
        s.pop()
    for clause in clauses:
        s.add(clause)
    require(s.check() == smt.unsat, "Cover not certified")
    print(f"{name} m={m}: b=(0,7,8), s=(6,5,4), t1=1, "
          f"2 x {3*m} full disjuncts, cover UNSAT, split UNSAT/UNSAT, "
          "single-allocation controls SAT/SAT")


if __name__ == "__main__":
    import z3
    import cvc5
    import cvc5.pythonic as cv
    controls()
    paired_controls()
    for count in (9, 10):
        replay(count, z3, "Z3 " + z3.get_version_string())
        replay(count, cv, "cvc5 " + cvc5.__version__)
    exhibits()


