#!/usr/bin/env python3
# LB2 exact checker (standard library only, integer arithmetic).   usage: python3 -I lb2_check.py witness.json [zonal_dir]
# Optional speed-up: env LB2_FLINT=1 evaluates the zonal polynomials with python-flint (exact integers, fmpz_mpoly), about 5x faster.
# The default (no env) path uses Python integers only; both paths are exact and give the same integer matrices.
#
# STATEMENT CHECKED.  Kernel (d1,d2), n = 5, s = 1/2, level-2 Lasserre program of de Laat-Leijenhorst-de Muinck Keizer
# (code LasserreSphericalCodes, las2.jl: las2_constraint / evaluate_zonal_matrix; zonal polynomial files pol-5-2-[l1, l2]-i-j.txt):
#     v(d1,d2) = inf { F_(0,0)[1,1] :  F_lam PSD (all lam),  <F, A^(1)> <= -1,  <F, A^(k)(S)> <= 0 for all admissible S, |S| = k = 2,3,4 }
# where A^(k)_lam(S) = sum over J1,J2 subset S, |J| <= 2, J1 u J2 = S of the zonal blocks (exactly as las2_constraint builds them) and
# admissible = Gram matrix of S PSD with off-diagonal entries in [-1, 1/2]  (4 unit vectors in R^5, pairwise angles >= 60 degrees).
# WITNESS: N = Nnum/2^ZQ, atoms (k, u, z) with u = Gram entries as integers over 2^Q, z = znum/2^ZQ >= 0.  The checker verifies EXACTLY
#   (1) every atom is admissible (integer principal minors >= 0, -2^Q <= u <= 2^(Q-1)), z >= 0;
#   (2) W_lam = E_11[lam=(0,0)] + N A^(1)_lam + sum_i z_i A^(k_i)_lam(S_i)  is positive definite for every lam
#       (all leading principal minors > 0, fraction-free Bareiss elimination on integer matrices).
# Then for every feasible F:  0 <= <F, W> = F_(0,0)[1,1] + N <F,A^(1)> + sum z_i <F, A(S_i)> <= F_(0,0)[1,1] - N,  so  v(d1,d2) >= N.
# This holds for the pointwise program, hence for every sum-of-squares version (any delta) with the same kernel (d1,d2).
import sys, json, itertools, os, hashlib, time
from fractions import Fraction
from math import gcd
t0 = time.time()
wf = sys.argv[1]; W = json.load(open(wf))
zdir = sys.argv[2] if len(sys.argv) > 2 else os.environ.get('LB2_ZDIR', '/tmp/lb2_zonal/5')  # cache packed in data/cache/zonalstore_5.tar.gz; run data/cache/get_zonal.sh first
d1, d2, Q, ZQ = W['d1'], W['d2'], W['Q'], W['ZQ']; ONE = 1 << Q; ndim = 5
lams = [(l1, l2) for l1 in range(d1 + 1) for l2 in range(0, min(l1, d1 - l1) + 1) if (l1 != l2 or l1 % 2 == 0)]   # |lam| <= d1, at most 2 rows, (l,l) only for l even
h = hashlib.sha256()
POL = {}; WS = {}; TUP = {}; DEN = {}
for lam in lams:
    l1, l2 = lam; ws = [k for k in range(0, l1 - l2 + 1) if (l2 + k) % 2 == 0]; dt = (d2 - l1 - l2) // 2
    t = []
    if lam == (0, 0): t.append((0, 0, 0))
    if l2 == 0: t.append((1, 0, 0))
    t += [(2, j, k) for j in range(dt + 1) for k in ws]            # admissible tuples (i, j, k), order as in las2.jl
    WS[lam] = ws; TUP[lam] = t; raw = {}; den = 1
    for i in ws:
        for j in ws:
            if j > i: continue
            fn = os.path.join(zdir, 'pol-%d-2-[%d, %d]-%d-%d.txt' % (ndim, l1, l2, i, j)); data = open(fn, 'rb').read(); h.update(data)
            rs = (l1 - i, l2 + i); cs = (l1 - j, l2 + j); mons = []
            for line in data.decode().splitlines():
                p = line.split()
                if len(p) < 5: continue
                ev = [int(x) for x in p[:4]]; c = Fraction(p[4].replace('//', '/'))
                fa = [rs[0] - (ev[0] + ev[2]), rs[1] - (ev[1] + ev[3]), cs[0] - (ev[0] + ev[1]), cs[1] - (ev[2] + ev[3])]
                assert all(x >= 0 and x % 2 == 0 for x in fa)
                e8 = ev + [x // 2 for x in fa]; assert sum(e8) == l1 + l2          # homogeneous of degree |lam| in the 8 base quantities
                mons.append((c, tuple((q, e) for q, e in enumerate(e8) if e))); den = den * c.denominator // gcd(den, c.denominator)
            raw[(i, j)] = mons
    DEN[lam] = den; POL[lam] = {key: [(int(c * den), m) for c, m in mons] for key, mons in raw.items()}
zhash = h.hexdigest()
FL = bool(os.environ.get('LB2_FLINT'))
if FL:
    from flint import fmpz_mpoly_ctx, Ordering
    _ctx = fmpz_mpoly_ctx.get(('x', 8), Ordering.lex)
    def _mk(mons):
        dct = {}
        for c, m in mons:
            e = [0] * 8
            for q, ee in m: e[q] = ee
            assert tuple(e) not in dct; dct[tuple(e)] = c
        return _ctx.from_dict(dct)
    POLF = {lam: {key: _mk(mons) for key, mons in POL[lam].items()} for lam in lams}
def terms(k):
    s = [()] + [tuple(c) for l in (1, 2) for c in itertools.combinations(range(k), l)]
    return [(s[a], s[b], 1 if a == b else 2) for a in range(len(s)) for b in range(a, len(s)) if sorted(set(s[a]) | set(s[b])) == list(range(k))]
TERMS = {k: terms(k) for k in (1, 2, 3, 4)}
def gram(k, u):
    G = [[ONE] * k for _ in range(k)]; e = 0
    for i in range(k):
        for j in range(i + 1, k): G[i][j] = G[j][i] = u[e]; e += 1
    return G
def det(M):
    n = len(M)
    if n == 1: return M[0][0]
    return sum((-1) ** c * M[0][c] * det([r[:c] + r[c + 1:] for r in M[1:]]) for c in range(n) if M[0][c])
def admissible(k, u):
    if len(u) != k * (k - 1) // 2 or not all(isinstance(v, int) and -ONE <= v <= ONE // 2 for v in u): return False
    G = gram(k, u)
    return all(det([[G[i][j] for j in S] for i in S]) >= 0 for r in range(2, k + 1) for S in itertools.combinations(range(k), r))
def powtab(q, mx):
    out = []
    for v in q:
        t = [1] * (mx + 1)
        for e in range(1, mx + 1): t[e] = t[e - 1] * v
        out.append(t)
    return out
def base8(u):   # scaled entries of S and the four scaling factors (scaling_factors in zonal_matrices_in_inner_products.jl), all times 2^Q
    return [u[2] + u[3] + u[4] + u[5], u[2] + u[3] - u[4] - u[5], u[2] - u[3] + u[4] - u[5], u[2] - u[3] - u[4] + u[5],
            2 * (ONE + u[0]), 2 * (ONE - u[0]), 2 * (ONE + u[1]), 2 * (ONE - u[1])]
def evalpol(mons, tab):
    tot = 0
    for c, m in mons:
        for q, e in m: c *= tab[q][e]
        tot += c
    return tot
# T[lam][a][b] = sum_atoms z * M_atom[a][b]  as integers; true value = T / (DEN[lam] * 2^ZQ * 2^(Q*(|lam| + j_a + j_b)))
T = {lam: [[0] * len(TUP[lam]) for _ in TUP[lam]] for lam in lams}
IX = {(lam, i): [(q, j, WS[lam].index(k)) for q, (ii, j, k) in enumerate(TUP[lam]) if ii == i] for lam in lams for i in (0, 1, 2)}
def add_atom(k, u, znum):
    G = gram(k, u)
    for J1, J2, f2 in TERMS[k]:
        i1, i2 = len(J1), len(J2); ips = [ONE] * 6
        if i1 > 0 and i2 > 0:
            a = [J1[0], J1[min(1, i1 - 1)]]; b = [J2[0], J2[min(1, i2 - 1)]]
            ips = [G[a[0]][a[1]], G[b[0]][b[1]], G[a[0]][b[0]], G[a[0]][b[1]], G[a[1]][b[0]], G[a[1]][b[1]]]
        elif i1 > 0: ips[0] = G[J1[0]][J1[min(1, i1 - 1)]]
        elif i2 > 0: ips[1] = G[J2[0]][J2[min(1, i2 - 1)]]
        ipsw = [ips[1], ips[0], ips[2], ips[4], ips[3], ips[5]]
        q8 = base8(ips); q8s = base8(ipsw)
        if not FL: tab = powtab(q8, d1 + 1); tabs = powtab(q8s, d1 + 1)
        pu = powtab([ips[0]], d2 // 2 + 1)[0]; pv = powtab([ips[1]], d2 // 2 + 1)[0]
        w = f2 * znum
        for lam in lams:
            r1 = IX[(lam, i1)]; r2 = IX[(lam, i2)]
            if not r1 or not r2: continue
            ws = WS[lam]; need1 = sorted({k1 for _, _, k1 in r1}); need2 = sorted({k2 for _, _, k2 in r2}); Zc = {}
            for k1 in need1:
                for k2 in need2:
                    w1, w2 = ws[k1], ws[k2]
                    if FL: Zc[(k1, k2)] = int(POLF[lam][(w1, w2)](*q8)) if w1 >= w2 else int(POLF[lam][(w2, w1)](*q8s))
                    else: Zc[(k1, k2)] = evalpol(POL[lam][(w1, w2)], tab) if w1 >= w2 else evalpol(POL[lam][(w2, w1)], tabs)
            Tl = T[lam]
            for (q1, j1, k1) in r1:
                row = Tl[q1]; a1 = w * pu[j1]; cache = {}
                for (q2, j2, k2) in r2:
                    c = cache.get(k2)
                    if c is None: c = cache[k2] = a1 * Zc[(k1, k2)]
                    row[q2] += c * pv[j2]
def posdef(M):     # exact: all leading principal minors > 0 (Bareiss)
    n = len(M); A = [r[:] for r in M]; prev = 1
    for k in range(n):
        if A[k][k] <= 0: return False, k
        for i in range(k + 1, n):
            for j in range(k + 1, n): A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return True, n
ok = True; Nnum = W['Nnum']; cnt = {2: 0, 3: 0, 4: 0}; seen = set()
assert isinstance(Nnum, int) and Nnum > 0
add_atom(1, [], Nnum)
for k, u, znum in W['atoms']:
    key = (k, tuple(u))
    if k not in (2, 3, 4) or not isinstance(znum, int) or znum < 0 or not admissible(k, u):
        print('FAIL: atom not admissible or negative weight', k, u, znum); ok = False; continue
    add_atom(k, u, znum); cnt[k] += 1
T[(0, 0)][0][0] += DEN[(0, 0)] << ZQ                       # E_11 of the (0,0) block (then doubled by the symmetrisation below)
hW = hashlib.sha256()
for lam in lams:
    b = len(TUP[lam]); S2 = [[T[lam][i][j] + T[lam][j][i] for j in range(b)] for i in range(b)]     # = 2 * W_lam * positive diagonal congruence
    if lam == (0, 0): assert S2[0][0] >= 2 * (DEN[lam] << ZQ)
    # bring all entries to one scale: multiply entry (a,b) by 2^(Q*(2*jmax - j_a - j_b)) = congruence by a positive diagonal matrix
    jm = max(j for _, j, _ in TUP[lam]); js = [j for _, j, _ in TUP[lam]]
    S2 = [[S2[i][j] << (Q * (2 * jm - js[i] - js[j])) for j in range(b)] for i in range(b)]
    hW.update(repr((lam, S2)).encode()); pd, where = posdef(S2)
    if not pd: print('FAIL: block', lam, 'size', b, 'not positive definite at leading minor', where + 1); ok = False
N = Fraction(Nnum, 1 << ZQ)
print('kernel (d1,d2) = (%d,%d)  blocks %d  sizes sum %d  atoms: k2 %d  k3 %d  k4 %d   Q %d  ZQ %d' % (d1, d2, len(lams), sum(len(TUP[l]) for l in lams), cnt[2], cnt[3], cnt[4], Q, ZQ))
print('arithmetic: ' + ('python-flint fmpz_mpoly (exact integers)' if FL else 'Python integers only (standard library)'))
print('zonal files sha256 (concatenation, in lam order): ' + zhash)
print('sha256 of the integer matrices 2*W_lam (scaled): ' + hW.hexdigest())
print('witness sha256: ' + hashlib.sha256(open(wf, 'rb').read()).hexdigest())
print('N = %d / 2^%d = %.12f' % (Nnum, ZQ, float(N)))
print(('PASS: exact. pointwise level-2 value at kernel (%d,%d) is >= N = %.9f' % (d1, d2, float(N))) if ok else 'FAIL')
print('time %.1fs' % (time.time() - t0))
sys.exit(0 if ok else 1)
