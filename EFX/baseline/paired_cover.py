"""Finite cover for four agents whose top pairs have one shared favorite.

Run python baseline/paired_cover.py from the EFX directory. Both backends build
fresh formulas from ownership strings. A solver's unknown never counts as proof.
"""
from argparse import ArgumentParser
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import json
import time

PAIRS = ((0, 1), (0, 6), (7, 5), (8, 4))
N, M = range(4), range(10)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def census():
    # After sorting agent 0's goods, sort the other three agents by (top, second).
    # Count weak regions by their names. Ties may put a profile in many regions.
    count = [0, 0, 0]
    for triple in combinations_with_replacement(permutations(M, 2), 3):
        pairs = ((0, 1), *triple)
        tops = {x for x, y in pairs}
        if len(tops) == 4:
            continue  # Hand case
        count[0] += 1
        if len(tops) == 3 and len({g for p in pairs for g in p}) == 7:
            count[1 + int(all(x != 0 for x, y in triple))] += 1
    require(count == [64344, 3360, 3360], "Cube census mismatch")
    print(f"{sum(count[1:])} of {count[0]} non-hand cubes ({count[1]} + {count[2]})")


def read_cover():
    data = json.loads(Path(__file__).with_name("tenpaired.json").read_text(encoding="utf-8"))
    require(isinstance(data, list) and len(data) == 170, "Expected 170 allocations")
    for a in data:
        require(type(a) is str and len(a) == 10 and set(a) == set("0123"), "Bad owners")
    require(len(data) == len(set(data)), "Duplicate allocation")
    return data


def replay_z3(data):
    import z3
    solver = z3.SolverFor("QF_LRA")
    v = [[z3.Real(f"x{i}_{g}") for g in M] for i in N]
    for row, (first, second) in zip(v, PAIRS):
        for g in M:
            solver.add(row[g] >= 0)
            if g != first:
                solver.add(row[first] >= row[g])
            if g not in (first, second):
                solver.add(row[second] >= row[g])
    for owners in data:
        a = [[g for g in M if int(owners[g]) == i] for i in N]
        failures = [sum(v[i][h] for h in a[i]) + 1 <= sum(v[i][h] for h in a[j] if h != g)
                    for i in N for j in N if i != j for g in a[j]]
        require(len(failures) == 30, "Missing inequality")
        solver.add(z3.Or(*failures))
    require(solver.check() == z3.unsat, "No Z3 proof")
    return f"Z3 {z3.get_version_string()} UNSAT with unit failure gaps"


def replay_cvc5(data):
    import cvc5
    from cvc5 import Kind as K
    tm = cvc5.TermManager()
    s = cvc5.Solver(tm)
    s.setLogic("QF_LRA")
    op = tm.mkTerm
    zero = tm.mkReal(0)
    w = {(i, g): tm.mkConst(tm.getRealSort(), f"u{i}_{g}") for i in N for g in M}
    for i, (x, y) in enumerate(PAIRS):
        s.assertFormula(op(K.GEQ, w[i, x], w[i, y]))
        for h in M:
            s.assertFormula(op(K.GEQ, w[i, h], zero))
            if h not in (x, y):
                s.assertFormula(op(K.GEQ, w[i, y], w[i, h]))
    for owners in data:
        totals = {(i, j): zero for i in N for j in N}
        for g in M:
            for i in N:
                ix = (i, int(owners[g]))
                totals[ix] = op(K.ADD, totals[ix], w[i, g])
        disj = []
        for g in M:
            j = int(owners[g])
            for i in N:
                if i != j:
                    disj.append(op(K.GT, totals[i, j], op(K.ADD, totals[i, i], w[i, g])))
        require(len(disj) == 30, "Missing inequality")
        s.assertFormula(op(K.OR, *disj))
    require(s.checkSat().isUnsat(), "No cvc5 proof")
    return f"cvc5 {cvc5.__version__} UNSAT with strict failures"


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--solver", choices=("z3", "cvc5", "both"), default="both")
    args = parser.parse_args()
    census()
    cover = read_cover()
    print(f"{len(cover)} complete allocations, {len(cover)*30} removal tests")
    for label, replay in (("z3", replay_z3), ("cvc5", replay_cvc5)):
        if args.solver in (label, "both"):
            start = time.perf_counter()
            print(replay(cover), f"({time.perf_counter()-start:.2f}s)", flush=True)

