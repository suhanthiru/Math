"""Exact constructive stress test of the weighted strip induction.

For the case with a deficit of odd rows. We keep the identity of each
original state throughout, preserve its mass and verify the expanded rows.
The last two steps are obtained by exact convex decomposition against the
verified table. No numerical LP is used here.
"""
import argparse, gzip, json, random
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import chain
from pathlib import Path

from check_gap_strip import need, ports, rows
from gap_strip import vertices

third, half = F(1,3), F(1,2)


def features(x):
    r = list(rows(x, 'adaptive'))
    need(not any(r[:3]))
    return list(x) + r[3:]


class Table:
    def __init__(self, path='cert/gap_strip.jsonl.gz'):
        self.rays = []
        self.bits = defaultdict(int)
        with gzip.open(path, 'rt') as f:
            for line in f:
                x, T = json.loads(line)
                a = features(x)
                need(min(a) >= 0)
                for j, y in enumerate(a):
                    if y:
                        self.bits[j] |= 1 << len(self.rays)
                self.rays.append((a, T))
        self.mask = (1 << len(self.rays)) - 1

    def decompose(self, x):
        # Subtract the maximum multiple of a ray in the current face.
        # A coordinate or a slack is set to zero in every iteration.
        b = features(x)
        options = self.mask
        while any(b):
            need(min(b) >= 0)
            for j, y in enumerate(b):
                if not y:
                    options &= ~self.bits[j]
            need(options > 0)
            a, T = self.rays[(options & -options).bit_length() - 1]
            t = min(F(y, z) for y, z in zip(b, a) if z)
            b = [y - t*z for y, z in zip(b, a)]
            m = t*sum(a[:12])/sum(term[0] for term in T)
            for w, s, links, rung in T:
                yield m*w, s, tuple(tuple(e % 4 for e in links if e//4 == q)
                                     for q in (0,1)), tuple(rung)


def align(left, right):
    """Interval coupling of two lists of (mass, object)."""
    L = [[w,s] for w,s in reversed(left) if w]
    R = [[w,s] for w,s in reversed(right) if w]
    while L and R:
        n = min(L[-1][0],R[-1][0])
        need(n > 0)
        yield n, L[-1][1], R[-1][1]
        for A in (L,R):
            A[-1][0] -= n
            if not A[-1][0]:
                A.pop()
    need(not L and not R, L, R)


def make_pairs(R, within):
    a = list(R)
    choices = [(0,1),(2,3)]
    if not within:
        choices = [(0,3),(1,2)] + choices + [(0,2),(1,3)]
    for i,j in choices:
        w = min(a[i],a[j])
        if w:
            yield w, (i,j)
            a[i] -= w
            a[j] -= w
    for i in range(4):
        if a[i]:
            yield a[i]/2, (i,i)


def summary(P):
    m = [F(0)]*12
    for w,(old,s,links,rung) in P:
        m[s] += w
    need(sum(m) == 1)
    return m


def advance(P, A, h, stats):
    m = summary(P)
    p = sum(m[:4])
    E = 1-p
    eps = E-third
    q = eps/2
    need(0 < eps <= F(2,9) and h >= 3 and sum(m[8:]) >= h*q)
    C = [4*w/3 for w in A]
    u = [sum(m[:2]), sum(m[2:4])]
    v = sum(m[2+i] for i in (4,8)) + sum(m[3+i] for i in (4,8))
    r = [sum(C[2*i:2*i+2])-u[i] for i in (0,1)]
    need(min(r) >= max(v,eps-v) >= q)
    # Pick the smallest feasible column 0, then allocate its entries.
    lo = [max(0,r[i]-C[2*i+1]) for i in (0,1)]
    hi = [min(r[i],C[2*i]) for i in (0,1)]
    s0 = max(q, sum(lo))
    need(s0 <= min(sum(hi),sum(r)-q))
    a = min(hi[0],s0-lo[1])
    R = [a,r[0]-a,s0-a,r[1]-s0+a]
    need(all(0 <= y <= z for y,z in zip(R,C)))
    x = F(0) if v >= eps else min(min(r),eps)
    lam = x/min(r)
    stats['within' if not lam else 'max' if lam == 1 else 'blend'] += 1
    pairs = [(w*c, L) for c,b in [(lam,False),(1-lam,True)]
             for w,L in make_pairs(R,b) if c]
    need(sum(w for w,(i,j) in pairs if i//2 != j//2) == x)
    need(sum(w for w,(i,j) in pairs if i%2 != j%2) >= eps-min(s0,sum(r)-s0))
    # Split out gaps before pairing. Priority within the gap rows is
    # immaterial. The different-row pairs come first on bit-zero rows.
    singles = [[],[]]
    gap, even = [], []
    todo = q
    for w, rec in P:
        s = rec[1]
        if s < 4:
            singles[s//2].append((w,rec))
        else:
            a = min(w,todo) if s >= 8 else 0
            if a:
                gap.append((a,rec,()))
                todo -= a
            if w > a:
                even.append((w-a,rec))
    need(todo == 0)
    even.sort(key=lambda z:(z[1][1]//2)%2)
    pairs.sort(key=lambda z:z[1][0]//2 == z[1][1]//2)
    assignments = gap + list(align(even,pairs))
    for i in (0,1):
        supplies = [(C[j]-R[j],(j,)) for j in [2*i,2*i+1]]
        assignments.extend(align(singles[i],supplies))
    Q = []
    for w,(old,s,links,U),L in assignments:
        mode = s//4 if L else 1
        bit = sum(j%2 for j in L)%2
        t = (s//2)%2 ^ (sum(j//2 for j in L)%2) ^ int(s >= 4)
        Q.append((w,(old,4*mode+2*bit+s%2,links+(L,),U+(1+t,))))
    return Q


def construct(m, matrices, table, stats):
    P = [(w,(i,i,(),())) for i,w in enumerate(m) if w]
    for j,A in enumerate(matrices[:-2]):
        P = advance(P,A,len(matrices)-j,stats)
    tail = defaultdict(list)
    state = defaultdict(list)
    for w,rec in P:
        state[rec[1]].append((w,rec))
    for w,s,L,U in table.decompose(summary(P) + matrices[-2] + matrices[-1]):
        tail[s].append((w,(L,U)))
    need(set(tail) == set(state))
    for j in state:
        for w,(old,s,links,rungs),(L,U) in align(state[j],tail[j]):
            yield w,old,links+L,rungs+U


def verify(m, matrices, law):
    """Check the actual ladder edges, independently of the pair construction."""
    h = len(matrices)
    mass = [F(0)]*12
    rail = [[F(0)]*4 for _ in range(h)]
    rung = [F(0)]*(h+1)
    for w,s,L,U in law:
        need(w > 0 and len(L) == h and len(U) == h+1)
        mass[s] += w
        a,b,c,d = ports(s)
        degree = [b,a] + [0]*(2*h-2) + [c,d]
        comp = [{j} for j in range(len(degree))]
        def put(i,j,z):
            degree[i] += z
            degree[j] += z
            both = comp[i] | comp[j]
            for t in both:
                comp[t] = both
        for t,z in enumerate(U):
            need(z in (1,2))
            rung[t] += w*z
            put(2*t,2*t+1,z)
        missing = 0
        for t,step in enumerate(L):
            need(len(step) in ([1] if s<4 else [2] if s<8 else [0,2]))
            missing += (len(step) == 0)
            for j in step:
                need(0 <= j < 4)
                rail[t][j] += w
                put(2*t+j//2,2*t+3-j%2,1)
        need(missing <= 1)
        need(all(d>0 and d%2==0 for d in degree))
        need(len(comp[0] if s<8 else comp[0]|comp[-1]) == len(degree))
    need(mass == m and sum(mass) == 1)
    need(all(3*z <= 4 for z in rung))
    need(all(3*z <= 4*w for L,A in zip(rail,matrices) for z,w in zip(L,A)))


def inputs(V,h,randomize,rng):
    # Vertex of the boundary polytope with the h-step gap bound.
    # Keep the left, first intermediate and final weights. Insert h-2
    # new intermediate marginals including the threshold. A and the
    # last step may be extremely sparse.
    m = [F(x,sum(V[:12])) for x in V[:12]]
    eps = 2*third-sum(m[:4])
    need(eps > 0)
    A = [F(x,sum(V[:12])) for x in V[12:16]]
    B = [F(x,sum(V[:12])) for x in V[16:]]
    b = A[1]+A[3]
    matrices = [A]
    for i in range(h-2):
        lo = 3*eps/8
        bp = rng.choice([lo,half,b,lo+(half-lo)*rng.randrange(11)/10])
        a = min(b,bp)*rng.choice([F(0),F(1),half])
        matrices.append([1-b-bp+a,bp-a,b-a,a])
        b = bp
    z = B[1]+B[3]
    a = rng.choice([F(0),F(1),half])*min(z,b)
    matrices.append([1-z-b+a,z-a,b-a,a])
    if randomize and rng.randrange(2):
        m = [m[i//4*4+2*(i%2)+i//2%2] for i in range(12)]
        matrices = [[a,c,b,d] for a,b,c,d in reversed(matrices)]
    return m,matrices


def test(args):
    table = Table()
    rng = random.Random(args.seed)
    counts = Counter()
    for h in args.length:
        V = [v for v in vertices(0,h,4,False) if 3*sum(v[:4]) < 2*sum(v[:12])]
        tested = 0
        stats = Counter()
        peak = 0
        rng.shuffle(V)
        for v in (V[:args.sample] if args.sample else V):
            m,A = inputs(v,h,True,rng)
            law = list(construct(m,A,table,stats))
            verify(m,A,law)
            peak = max(peak,len(law))
            tested += 1
        print('PROPAGATION_OK',h,'input pool',len(V),'tested',tested,'peak',peak,
              dict(stats),flush=True)
        counts.update(stats)
        counts['instances'] += tested
    print('LIFT_TEST_OK',dict(counts))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--length',type=int,nargs='+',default=[3,4,7,13])
    p.add_argument('--seed',type=int,default=431)
    p.add_argument('--sample',type=int,default=100)
    test(p.parse_args())
