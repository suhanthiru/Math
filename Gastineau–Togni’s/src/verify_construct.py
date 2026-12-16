"""Check constructive outputs with actual walks in the simple line graph.

Uses just the standard library. Independent of the construction and of the
closed-neighborhood tests. For a negative record check isomorphism to one
of the two graphs whose entire SAT proofs are checked by check_unsat.py.
"""
from collections import Counter
from pathlib import Path
from check_unsat import read_graph


def validate(n, es, colors, bound=None):
    assert es == sorted(set(es))
    assert colors is not None and len(colors) == len(es) and set(colors) <= set('0123')
    inc = [[] for _ in range(n)]
    for i, (x, y) in enumerate(es):
        assert 0 <= x < y < n
        inc[x].append(i)
        inc[y].append(i)
    assert all(len(row) <= 3 for row in inc)
    reached = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        for i in inc[u]:
            for v in es[i]:
                if v not in reached:
                    todo.append(v)
                    reached.add(v)
    assert len(reached) == n
    line = [set(inc[x]+inc[y])-{i} for i, (x, y) in enumerate(es)]
    count = 0
    for i, (x, y) in enumerate(es):
        if colors[i] != '3':
            assert all(colors[j] != colors[i] for j in line[i])
        else:
            count += 1
            assert len(inc[x]) == len(inc[y]) == 3
            near = {i}
            for _ in range(3):
                near = near | {j for k in near for j in line[k]}
            assert all(colors[j] != '3' for j in near-{i})
    assert bound is None or count <= bound
    return count


def identify(n, es):
    name = {10: 'petersen', 12: 'tietze'}[n]
    m, model = read_graph(Path('proofs', name+'.g6').read_bytes().strip())
    assert m == n and len(es) == len(model)
    # Enumerate injections from a connected ordering of the model.
    order = [0]
    while len(order) < n:
        order.append(next(y for e in model for y in e if y not in order and sum(e)-y in order))
    def complete(p):
        if len(p) == n:
            return {tuple(sorted((p[i],p[j]))) for i,j in model} == set(es)
        i = order[len(p)]
        links = [j for j in p if tuple(sorted((i,j))) in model]
        return any(complete({**p, i:x}) for x in range(n) if x not in p.values()
                   and all(tuple(sorted((x,p[j]))) in es for j in links))
    assert complete({})
    return name


def check():
    total = 0
    obstructions = []
    for n in range(4, 19, 2):
        graphs = Path(f'results/c{n}.g6').read_bytes().splitlines()
        colors = Path(f'results/c{n}.pack').read_text().splitlines()
        tally = Counter()
        for record, word in zip(graphs, colors, strict=True):
            m, es = read_graph(record)
            assert n == m
            if word == 'UNSAT':
                obstructions.append(identify(n, es))
            else:
                tally[validate(n, es, word)] += 1
            total += 1
        print(n, 'inputs', len(graphs), 'packing counts by fourth class size', sorted(tally.items()))
    assert obstructions == ['petersen','tietze']
    print(total, 'cubic inputs,', total-2, 'verified packings. Exceptions:', *obstructions)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    check()
