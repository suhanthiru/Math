"""Exact checker and independent small-graph checks for (1,1,1,3).

All graph I/O is graph6. Edges are sorted lexicographically after normalizing
their ends, and an output string assigns colors 0,1,2,3 in that order.
"""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver


def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges)


def standard():
    p = nx.petersen_graph()
    # Replace vertex 0 by a triangle on 0,10,11.
    t = p.copy()
    for i, u in enumerate(sorted(p[0])):
        t.remove_edge(0, u)
        t.add_edge((0, 10, 11)[i], u)
    nx.add_cycle(t, [0, 10, 11])
    return p, t


def check_graph(g):
    assert not g.is_directed() and not g.is_multigraph()
    assert nx.number_of_selfloops(g) == 0 and nx.is_connected(g)
    assert all(d == 3 for _, d in g.degree)


def verify(g, colors):
    # Uses distances between endpoints in G, not the line graph.
    es = edges(g)
    assert len(es) == len(colors) and set(colors) <= set('0123')
    for (e,c),(f,d) in combinations(zip(es, colors),2):
        if c != d:
            continue
        assert set(e).isdisjoint(f)
        if c == '3':
            assert min(nx.shortest_path_length(g,u,v) for u in e for v in f) >= 3
    return True


def cnf(g, avoid=(), units=None):
    es = edges(g)
    lg = nx.line_graph(g)
    lg = nx.relabel_nodes(lg,{e:tuple(sorted(e)) for e in lg})
    dist = dict(nx.all_pairs_shortest_path_length(lg, cutoff=3))
    def var(i,c):
        return 4*i + c + 1
    clauses = []
    for i,e in enumerate(es):
        v = [var(i,c) for c in range(4)]
        clauses.append(v)
        clauses.extend([-a,-b] for a,b in combinations(v,2))
        if not set(e).isdisjoint(avoid):
            clauses.append([-v[-1]])
        if units and i in units:
            clauses.append([v[units[i]]])
        for j in range(i):
            d = dist[e].get(es[j],4)
            if d == 1:
                clauses.extend([-var(i,c),-var(j,c)] for c in range(3))
            if d <= 3:
                clauses.append([-var(i,3),-var(j,3)])
    return clauses


def solve(g, avoid=(), units=None, proof=None):
    clauses = cnf(g, avoid, units)
    with Solver(name="g4", bootstrap_with=clauses, with_proof=proof is not None) as s:
        if not s.solve():
            if proof is not None:
                Path(str(proof)+".cnf").write_text(
                    f"p cnf {4*g.size()} {len(clauses)}\n" +
                    ''.join(' '.join(map(str,cl))+' 0\n' for cl in clauses),encoding='ascii',newline='\n')
                Path(str(proof)+".drat").write_text('\n'.join(s.get_proof())+'\n',encoding='ascii',newline='\n')
            return None
        model = set(s.get_model())
        sol = ''.join(str(next(c for c in range(4) if 4*i+c+1 in model)) for i in range(g.size()))
        verify(g, sol)
        return sol


def exhaustive(g, forbidden=()):
    # Enumerate possible exceptional edge subsets independently. On the
    # complement use an ordinary matching decomposition by direct recursion.
    es = edges(g)
    ball = [set(e).union(*(set(g[v]) for v in e)) for e in es]
    chosen = set()
    used = [set() for _ in range(3)]
    def ordinary(i):
        if i == len(es):
            return True
        if i in chosen:
            return ordinary(i+1)
        a,b = es[i]
        for taken in used:
            if a not in taken and b not in taken:
                taken.update((a,b))
                if ordinary(i+1):
                    return True
                taken.difference_update((a,b))
        return False
    def select(i,blocked):
        if ordinary(0):
            return True
        for j in range(i,len(es)):
            if ball[j].isdisjoint(blocked) and set(es[j]).isdisjoint(forbidden):
                chosen.add(j)
                if select(j+1, blocked | ball[j]):
                    return True
                chosen.remove(j)
        return False
    return select(0,set())


def tests():
    for name,g in zip(("petersen","tietze"),standard()):
        check_graph(g)
        d = nx.diameter(nx.line_graph(g))
        assert solve(g, proof=Path("proofs")/name) is None
        assert not exhaustive(g)
        enc = nx.to_graph6_bytes(g,header=False).strip().decode()
        Path(f"proofs/{name}.g6").write_text(enc+"\n",encoding='ascii',newline='\n')
        print(name,enc,g.order(),g.size(),"line diameter",d,"UNSAT")
    # Every connected subcubic graph from the atlas (orders 1-7,
    # omitting the single vertex), plus every generated small cubic input.
    small = [g for g in nx.graph_atlas_g() if len(g)>1 and nx.is_connected(g)
             and max(dict(g.degree()).values())<=3]
    for n in range(4,13,2):
        src = Path(f"results/c{n}.g6")
        if src.is_file():
            small.extend(nx.from_graph6_bytes(b) for b in src.read_bytes().splitlines())
    counts=Counter()
    for g in small:
        for forbidden in (set(),set(g),{0}):
            ok = solve(g,forbidden) is not None
            assert ok == exhaustive(g,forbidden)
            counts[("free" if not forbidden else "ordinary" if len(forbidden)>1 else "root",ok)]+=1
    print(len(small),"small test instances", sorted(counts.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('graph6',nargs='*')
    ap.add_argument('--test',action='store_true')
    args=ap.parse_args()
    if args.test:
        tests()
    for word in args.graph6:
        g = nx.from_graph6_bytes(word.encode())
        check_graph(g)
        print(word, solve(g) or "UNSAT")
