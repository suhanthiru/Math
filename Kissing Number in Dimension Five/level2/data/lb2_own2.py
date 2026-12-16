#!/usr/bin/env python3
# Checker's own replay of an LB2 witness (written from las2.jl / zonal_matrices_in_inner_products.jl / util.jl, not from lb2_check.py).
# usage: python3 -I lb2_own.py witness.json zonal_dir [N_override_num/den] [--psd]
# Exact arithmetic with python-flint fmpq / fmpq_mpoly. PD test = exact LDL^T pivots (no pivoting) all > 0.
# --psd: test positive SEMIdefiniteness instead (exact LDL with symmetric pivoting), used for the D5 control.
import sys, os, json, itertools, hashlib, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import fmpq, fmpq_mpoly_ctx, Ordering
t0 = time.time()
args = [a for a in sys.argv[1:] if not a.startswith('--')]
PSD = '--psd' in sys.argv
W = json.load(open(args[0])); zdir = args[1]
n = 5; t = 2
d1, d2 = W['d1'], W['d2']; Q, ZQ = W['Q'], W['ZQ']
N = fmpq(W['Nnum'], 2 ** ZQ)
if len(args) > 2:
    a, b = args[2].split('/'); N = fmpq(int(a), int(b))

def lambdas2(d):  # util.jl lambdas(2, d)
    return [(l1, l2) for l1 in range(d + 1) for l2 in range(min(d - l1, l1) + 1)]
irreps = [lam for lam in lambdas2(d1) if lam[0] != lam[1] or lam[0] % 2 == 0]
def countels(lam, j, k): return lam[0] - k if j == 1 else lam[1] + k
weven = {lam: [k for k in range(lam[0] - lam[1] + 1) if countels(lam, 2, k) % 2 == 0] for lam in irreps}
dten = {lam: (d2 - sum(lam)) // 2 for lam in irreps}
def isadm(lam, i, j, k):
    if i == 0: return sum(lam) == 0 and j == 0 and k == 0
    if i == 1: return lam[1] == 0 and j == 0 and k == 0
    return countels(lam, 2, k) % 2 == 0
def admt(lam, i): return [(j, k) for j in range(dten[lam] + 1) for k in weven[lam] if isadm(lam, i, j, k)]
tuples = {lam: [(i, j, k) for i in (0, 1, 2) for (j, k) in admt(lam, i)] for lam in irreps}
tidx = {lam: {tp: q for q, tp in enumerate(tuples[lam])} for lam in irreps}

ctx = fmpq_mpoly_ctx.get(('s', 4), Ordering.lex)
POLS = {}  # (lam, i, j) -> list of (fa exponent tuple (halved), fmpq_mpoly in 4 scaled-S variables)
hz = hashlib.sha256()
for lam in irreps:
    ws = weven[lam]
    for i in ws:
        for j in ws:
            if j > i: continue
            fn = os.path.join(zdir, 'pol-%d-%d-[%d, %d]-%d-%d.txt' % (n, t, lam[0], lam[1], i, j))
            raw = open(fn, 'rb').read(); hz.update(raw)
            rows = [countels(lam, 1, i), countels(lam, 2, i)]; cols = [countels(lam, 1, j), countels(lam, 2, j)]
            groups = {}
            for line in raw.decode().splitlines():
                p = line.split()
                if not p: continue
                ev = [int(x) for x in p[:-1]]; assert len(ev) == 4
                num, _, den = p[-1].partition('//'); c = fmpq(int(num), int(den) if den else 1)
                # exp_mat = reshape(ev,2,2) column-major: [[ev0, ev2],[ev1, ev3]]
                cur_rows = [ev[0] + ev[2], ev[1] + ev[3]]; cur_cols = [ev[0] + ev[1], ev[2] + ev[3]]
                fa = [rows[0] - cur_rows[0], rows[1] - cur_rows[1], cols[0] - cur_cols[0], cols[1] - cur_cols[1]]
                # factorsx = [e1, e2] (row k -> pols[k]), factorsy = [e3, e4] (col k -> pols[2+k])
                assert all(x % 2 == 0 and x >= 0 for x in fa), (fn, ev, fa)
                key = tuple(x // 2 for x in fa)
                groups.setdefault(key, {})
                e = tuple(ev); assert e not in groups[key]; groups[key][e] = c
            POLS[(lam, i, j)] = [(key, ctx.from_dict(dct)) for key, dct in groups.items()]

def zonal(lam, w1, w2, u):  # evaluate_zonal_matrix(n, lam, w1, w2, u)
    i, j = max(w1, w2), min(w1, w2)
    if i != w1: u = [u[1], u[0], u[2], u[4], u[3], u[5]]
    Ss = [u[2] + u[3] + u[4] + u[5], u[2] + u[3] - u[4] - u[5], u[2] - u[3] + u[4] - u[5], u[2] - u[3] - u[4] + u[5]]
    # Sscaled = [u3+u4+u5+u6  u3-u4+u5-u6; u3+u4-u5-u6  u3-u4-u5+u6], flattened column-major
    pols = [2 * (1 + u[0]), 2 * (1 - u[0]), 2 * (1 + u[1]), 2 * (1 - u[1])]
    res = fmpq(0)
    for key, P in POLS[(lam, i, j)]:
        f = fmpq(1)
        for q in range(4):
            if key[q]: f *= pols[q] ** key[q]
        res += f * P(*Ss)
    return res

def subsets(k): return [()] + [c for l in (1, 2) for c in itertools.combinations(range(k), l)]
M = {lam: [[fmpq(0)] * len(tuples[lam]) for _ in tuples[lam]] for lam in irreps}
def add(k, G, z):
    s = subsets(k)
    for a in range(len(s)):
        for b in range(a, len(s)):
            J1, J2 = s[a], s[b]
            if sorted(set(J1) | set(J2)) != list(range(k)): continue
            i1, i2 = len(J1), len(J2)
            f11 = lambda x, y: G[J1[min(x, i1) - 1]][J1[min(y, i1) - 1]]
            f22 = lambda x, y: G[J2[min(x, i2) - 1]][J2[min(y, i2) - 1]]
            f12 = lambda x, y: G[J1[min(x, i1) - 1]][J2[min(y, i2) - 1]]
            if i1 > 0 and i2 > 0:
                ips = [f11(1, 2), f22(1, 2), f12(1, 1), f12(1, 2), f12(2, 1), f12(2, 2)]
            else:
                ips = [fmpq(1)] * 6
                if i1 > 0: ips[0] = f11(1, 2)
                elif i2 > 0: ips[1] = f22(1, 2)
            f = fmpq(1, 2) * (2 if J1 != J2 else 1) * z
            for lam in irreps:
                A1 = admt(lam, i1); A2 = admt(lam, i2)
                if not A1 or not A2: continue
                zc = {}
                for (j1, k1) in A1:
                    for (j2, k2) in A2:
                        if (k1, k2) not in zc: zc[(k1, k2)] = zonal(lam, k1, k2, ips)
                        zv = ips[0] ** j1 * ips[1] ** j2 * zc[(k1, k2)]
                        ia = tidx[lam][(i1, j1, k1)]; ib = tidx[lam][(i2, j2, k2)]
                        M[lam][ia][ib] += f * zv; M[lam][ib][ia] += f * zv

def det(A):
    if len(A) == 1: return A[0][0]
    return sum((-1) ** c * A[0][c] * det([r[:c] + r[c + 1:] for r in A[1:]]) for c in range(len(A)))
def admissible(k, G):  # Gram PSD (all principal minors >= 0), off-diagonal in [-1, 1/2]
    if any(not (-1 <= G[i][j] <= fmpq(1, 2)) for i in range(k) for j in range(k) if i != j): return False
    return all(det([[G[a][b] for b in S] for a in S]) >= 0 for r in range(1, k + 1) for S in itertools.combinations(range(k), r))

ONE = W.get('den', 2 ** Q); cnt = {}; bad = 0
PART = [a for a in sys.argv if a.startswith('--part=')]
pi, pm = (int(x) for x in PART[0][7:].split('/')) if PART else (0, 1)
MG = [a for a in sys.argv if a.startswith('--merge=')]
if MG: pi, pm = 0, int(MG[0][8:])
MO = '--mergeonly' in sys.argv
if pi == 0 and not MO: add(1, [[fmpq(1)]], N)
for idx, (k, u, zn) in enumerate(W['atoms']):
    if MO: break
    if idx % pm != pi: continue
    assert k in (2, 3, 4) and len(u) == k * (k - 1) // 2 and all(isinstance(x, int) for x in u) and isinstance(zn, int)
    G = [[fmpq(1)] * k for _ in range(k)]; e = 0
    for i in range(k):
        for j in range(i + 1, k): G[i][j] = G[j][i] = fmpq(u[e], ONE); e += 1
    if zn < 0 or ("--noadm" not in sys.argv and not admissible(k, G)): bad += 1; print('BAD atom', idx, k, u, zn); continue
    add(k, G, fmpq(zn, 2 ** ZQ)); cnt[k] = cnt.get(k, 0) + 1
    if idx % 5000 == 0: print('atoms', idx, '%.0fs' % (time.time() - t0), flush=True)
if pi == 0 and not MO: M[(0, 0)][0][0] += 1   # objective E_11 of block (0,0), tuple (0,0,0)
if PART:
    json.dump({'part': [pi, pm], 'cnt': cnt, 'bad': bad, 'M': {repr(l): [[str(x) for x in r] for r in M[l]] for l in irreps}}, open(args[0] + '.part%d_%d' % (pi, pm), 'w'))
    open(args[0] + '.part%d_%d.done' % (pi, pm), 'w').write('1')
    print('part done', pi, pm, cnt, 'bad', bad, '%.0fs' % (time.time() - t0)); sys.exit(0)
for f in [a for a in sys.argv if a.startswith('--merge=')]:
    m = int(f[8:])
    for q in range(0 if MO else 1, m):
        fq = args[0] + '.part%d_%d' % (q, m)
        while not os.path.exists(fq + '.done'): time.sleep(10)
        Pq = json.load(open(fq)); bad += Pq['bad']
        for kk, v in Pq['cnt'].items(): cnt[int(kk)] = cnt.get(int(kk), 0) + v
        for l in irreps:
            B = Pq['M'][repr(l)]
            for i in range(len(B)):
                for j in range(len(B)):
                    a, _, b = B[i][j].partition('/'); M[l][i][j] += fmpq(int(a), int(b) if b else 1)

def ldl_pd(A):  # exact; returns (True, min pivot) or (False, index)
    A = [r[:] for r in A]; nn = len(A); piv = []
    for c in range(nn):
        p = A[c][c]
        if p <= 0: return False, c, piv
        piv.append(p)
        for r in range(c + 1, nn):
            if A[r][c] == 0: continue
            m = A[r][c] / p
            for q in range(c + 1, nn): A[r][q] -= m * A[c][q]
    return True, nn, piv
def ldl_psd(A):  # exact PSD test with diagonal pivoting
    A = [r[:] for r in A]; idxs = list(range(len(A)))
    while idxs:
        c = max(idxs, key=lambda i: A[i][i])
        if A[c][c] < 0: return False
        if A[c][c] == 0:
            if any(A[c][j] != 0 for j in idxs): return False
            idxs.remove(c); continue
        p = A[c][c]; idxs.remove(c)
        for r in idxs:
            if A[r][c] == 0: continue
            m = A[r][c] / p
            for q in idxs: A[r][q] -= m * A[c][q]
        for r in idxs:
            for q in idxs:
                pass
    return True
ok = bad == 0; minp = None
hm = hashlib.sha256()
for lam in irreps:
    A = M[lam]
    assert all(A[i][j] == A[j][i] for i in range(len(A)) for j in range(len(A)))
    hm.update(repr((lam, [[str(x) for x in r] for r in A])).encode())
    if PSD:
        r = ldl_psd(A)
        if not r: ok = False; print('NOT PSD block', lam)
    else:
        r, where, piv = ldl_pd(A)
        if not r: ok = False; print('NOT PD block', lam, 'size', len(A), 'pivot', where + 1)
        else:
            mp = min(float(x) for x in piv)
            minp = mp if minp is None else min(minp, mp)
print('kernel (%d,%d)  blocks %d  sizes sum %d  atoms %s  bad %d' % (d1, d2, len(irreps), sum(len(tuples[l]) for l in irreps), cnt, bad))
print('zonal sha256 (concat, my lam order):', hz.hexdigest())
print('matrix sha256:', hm.hexdigest())
print('witness sha256:', hashlib.sha256(open(args[0], 'rb').read()).hexdigest())
print('N =', N, '= %.12f' % (int(N.p) / int(N.q)))
print('min LDL pivot (float, info only):', minp)
print(('ACCEPT' if ok else 'REJECT') + ('  (PSD test)' if PSD else '  (PD test)'))
print('time %.1fs' % (time.time() - t0))
sys.exit(0 if ok else 1)   # 27 Nov (Checker exit-fix): negative final verdict (REJECT) must exit nonzero
