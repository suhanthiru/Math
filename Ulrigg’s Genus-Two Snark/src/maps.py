"""Reference rotation, surface, matching and multipole routines. All labels 0-based."""
from collections import Counter
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / 'data'
OUT = ROOT / 'results'
B_CODE = 'Q???C@?GCoOoDO[?CcAO_?k?J??'


def check(ok, message="failed invariant"):
    if not ok:
        raise ValueError(message)


def adjacent(n, edges):
    adj = [[] for _ in range(n)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    return [sorted(row) for row in adj]


def graph6(code):
    code = code.strip().removeprefix('>>graph6<<')
    n = ord(code[0]) - 63
    check(0 < n < 63)
    bits = ''.join(format(ord(c) - 63, '06b') for c in code[1:])
    m = n*(n-1)//2
    check(len(bits) == (m+5)//6*6 and '1' not in bits[m:])
    return adjacent(n, [(i, j) for j in range(n) for i in range(j)
                        if bits[j*(j-1)//2+i] == '1'])


def encode(adj):
    n = len(adj)
    check(n < 63)
    bits = ''.join('1' if i in adj[j] else '0' for j in range(n) for i in range(j))
    bits += '0' * (-len(bits) % 6)
    return chr(63+n)+''.join(chr(int(bits[i:i+6], 2)+63) for i in range(0, len(bits), 6))


def edges(rot):
    return sorted((v, w) for v, row in enumerate(rot) for w in row if v < w)


def walk(f):
    return list(zip(f, f[1:]+f[:1]))


def canon(f):
    i = f.index(min(f))
    return tuple(f[i:]+f[:i])


def compare_fs(a, b):
    return sorted(map(canon, a)) == sorted(map(canon, b))


def load_map(name):
    base = DATA/'ulrigg'/name
    lines = (base/'rotation.txt').read_text().splitlines()
    n, m = map(int, lines.pop(0).split())
    rot = [[int(x)-1 for x in row.split()] for row in lines]
    check(n == len(rot) and m == len(edges(rot)))
    fs = []
    for line in (base/'faces.txt').read_text().splitlines():
        a = [int(x)-1 for x in line.split()]
        check(a[0] == a[-1])
        fs.append(a[:-1])
    return rot, fs


def graph_ok(rot):
    n = len(rot)
    for v, row in enumerate(rot):
        check(len(row) >= 3 and len(row) == len(set(row)) and v not in row)
        check(all(0 <= w < n and v in rot[w] for w in row))
    found = {0}
    stack = [0]
    while stack:
        for w in rot[stack.pop()]:
            if w not in found:
                found.add(w)
                stack.append(w)
    check(len(found) == n)


def trace(rot, step=1):
    """Take (u,v) to (v,next after u around v)."""
    graph_ok(rot)
    check(step in (1,-1))
    perm = {(u, v): (v, row[(i+step) % len(row)])
            for v, row in enumerate(rot) for i, u in enumerate(row)}
    check(set(perm) == set(perm.values()))
    cycles = []
    while perm:
        start = next(iter(perm))
        d = start
        f = []
        while True:
            f.append(d[0])
            d = perm.pop(d)
            if d == start:
                break
        cycles.append(f)
    return [list(f) for f in sorted(map(canon, cycles))]


def audit(rot, fs=None):
    """Check connectedness, all darts, face simplicity, edge and vertex intersections."""
    faces = trace(rot)
    if fs is not None:
        check(compare_fs(faces, fs), "published face list mismatch")
    n, m, k = len(rot), len(edges(rot)), len(faces)
    chi = n-m+k
    check(chi <= 2 and chi % 2 == 0)
    simple = all(len(f) >= 3 and len(f) == len(set(f)) for f in faces)
    ve = [set(f) for f in faces]
    ed = [{tuple(sorted(e)) for e in walk(f)} for f in faces]
    weak, poly = simple, simple
    for i, j in combinations(range(k), 2):
        e, v = ed[i] & ed[j], ve[i] & ve[j]
        weak &= len(e) <= 1
        poly &= ((not e and len(v) <= 1) or (len(e) == 1 and set(next(iter(e))) == v))
    # How many edges do the two opposite pairs share at a given 4-vertex?
    opposites = {}
    if simple:
        for z, row in enumerate(rot):
            if len(row) == 4:
                inds = [next(i for i,f in enumerate(faces) if (z, x) in walk(f)) for x in row]
                check(len(set(inds)) == 4)
                opposites[z] = [len(ed[inds[i]] & ed[inds[i+2]]) for i in (0, 1)]
    return dict(V=n, E=m, F=k, genus=1-chi//2, cycles=simple, weak=weak,
                poly=poly, opposite=opposites)


def isomorphism(graph, target, *, oriented=False, requirements=None):
    """Small backtracking isomorphism with optional cyclic order and set constraints."""
    n = len(graph)
    if n != len(target):
        return None
    constraints = requirements or []
    def candidate(v, w):
        if len(graph[v]) != len(target[w]):
            return False
        return all((v in a) == (w in b) for a, b in constraints)
    pool = [[w for w in range(n) if candidate(v,w)] for v in range(n)]
    f = {}
    used = set()
    def solve():
        if len(f) == n:
            return [f[i] for i in range(n)]
        v = max((v for v in range(n) if v not in f),
                key=lambda v:(sum(x in f for x in graph[v]),-len(pool[v])))
        for w in pool[v]:
            if w in used or any((u in graph[v]) != (x in target[w]) for u,x in f.items()):
                continue
            f[v] = w
            used.add(w)
            if not oriented or all(any(all(y not in f or f[y] == row[(i+j)%len(row)]
                                           for j,y in enumerate(graph[u]))
                                       for i in range(len(row)))
                                   for u in [v]+[a for a in graph[v] if a in f]
                                   for row in [target[f[u]]]):
                ans = solve()
                if ans is not None:
                    return ans
            del f[v]
            used.remove(w)
        return None
    return solve()


def matching_check(rot):
    """Enumerate perfect matchings and retain an odd complementary cycle for each.

    A Tait coloring exists iff some complementary 2-factor consists of even cycles.
    """
    graph_ok(rot)
    check(all(len(row)==3 for row in rot))
    n = len(rot)
    mate = [-1]*n
    ans = []
    def recurse(rem):
        if rem:
            i = min(rem, key=lambda v:sum(w in rem for w in rot[v]))
            for j in rot[i]:
                if j in rem:
                    mate[i], mate[j] = j, i
                    recurse(rem - {i,j})
            return
        seen = set()
        for start in range(n):
            if start not in seen:
                v, prev = start, None
                f = []
                while v not in seen:
                    f.append(v)
                    seen.add(v)
                    prev, v = v, next(u for u in rot[v] if u != mate[v] and u != prev)
                check(v == start)
                if len(f)%2:
                    ans.append(([x for v,x in enumerate(mate) if v < x], f))
                    return
        raise ValueError(f"even complementary cycles for {mate}")
    recurse(set(range(n)))
    check(ans)
    return ans


def boundary_counts(rot, z):
    """Count colorings of rot-z with four stubs, with colors fixed at one cubic vertex."""
    check(len(rot[z]) == 4 and all(i==z or len(a)==3 for i,a in enumerate(rot)))
    e = sorted(edges(rot))
    num = {p:i for i,p in enumerate(e)}
    incident = [[num[tuple(sorted((v,w)))] for w in row] for v,row in enumerate(rot)]
    col = [0]*len(e)
    for c,j in enumerate(incident[int(z==0)],1):
        col[j] = c
    ans = Counter()
    def branch():
        free, mask = None, None
        for i,row in enumerate(incident):
            if i == z:
                continue
            used, unknown = 0, []
            for j in row:
                c = col[j]
                if not c:
                    unknown.append(j)
                elif used & (1<<c):
                    return
                else:
                    used |= 1<<c
            if unknown and (free is None or len(unknown) < len(free)):
                free, mask = unknown, 14 ^ used
        if free is None:
            w = [col[j] for j in incident[z]]
            norm = ''.join(str(list(dict.fromkeys(w)).index(x)+1) for x in w)
            check(norm in ('1111','1212','1122','1221'))
            ans[norm] += 1
        else:
            for c in (1,2,3):
                if mask & (1<<c):
                    col[free[0]] = c
                    branch()
                    col[free[0]] = 0
    branch()
    return dict(sorted(ans.items()))
