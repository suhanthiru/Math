"""Independent certificate referee. Reads data only, never imports the submission.

The scalar coefficient test uses the characteristic polynomial in the original
Gram basis. Every arithmetic operation on mathematical data is exact.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from csv import DictReader
from argparse import ArgumentParser
import gzip
import json
import time
from flint import fmpq as Q, fmpq_mat as Matrix, fmpz_mat as ZMatrix

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def rat(x):
    a, _, b = str(x).partition("/")
    return Q(int(a), int(b or "1"))


def target(n, h, k):
    assert type(n) is int and 0 < n and 0 <= h <= 2 and 0 <= k < 1
    p = 1 - k*h
    slow = 1/(1+n*h) if not k else (k/(k-1+p**(-n)) if p else Q(0))
    osc = abs(1-h)**n
    den = 1+(1-k)*h*sum(p**i for i in range(n))
    assert den >= 1 and slow * den == p**n
    return max(osc, slow), slow, osc


def objective(x, k, tau):
    """Compute a value and gradient directly from the two scalar pieces."""
    if tau is None or abs(x) <= tau:
        return x*x/2, x
    sign = 1 if x > 0 else -1
    return k*x*x/2+(1-k)*tau*(abs(x)-tau/2), k*x+(1-k)*tau*sign


def primal(n, h, k, tau, expected):
    x = Q(1)
    trip = []
    for _ in range(n+1):
        val, g = objective(x, k, tau)
        trip.append((x, val, g))
        x = x-h*g
    assert abs(g) == expected
    trip.append((Q(0), Q(0), Q(0)))
    slack = []
    for x, f, g in trip:
        row = []
        for y, l, u in trip:
            # THG interpolation, no normalized model used.
            dx, dg = x-y, g-u
            q = 2*(f-l-u*dx) - dg*dg - k*(dx-dg)**2/(1-k)
            assert q >= 0
            row.append(q)
        slack.append(row)
    col = Matrix([[Q(1)]] + [[g] for _, _, g in trip[:-1]])
    return col, slack


def matrices(n, h, k, d, weights):
    # Last row is the stationary point at zero, column zero is x0.
    m = n+2
    W, B, X, G, J = [Matrix(m, m) for _ in range(5)]
    for i, j, t in weights:
        assert 0 <= i < m and 0 <= j < m and i != j
        assert W[i,j] == 0
        W[i,j] = rat(t)
        assert W[i,j] > 0
    for i in range(m):
        B[i,i] = sum(W[i,j] for j in range(m))
        assert B[i,i] == sum(W[j,i] for j in range(m)), "value terms do not cancel"
        if i == m-1:
            break
        X[i,0] = 1
        for j in range(1, i+1):
            X[i,j] = -h
        G[i,i+1] = 1
    B -= W
    J[0,0] = 1
    J[m-1,m-1] = -d*d
    # For a balanced flow B = diag(W1)-W, sum W_ij times the squared
    # differences of Y equals 2 Y^T B Y as a quadratic form. The linear
    # inner product with the gradient at j contributes 2 X^T B G.
    Y = X-G
    C = X.transpose()*B*G - G.transpose()*B*G - Y.transpose()*B*Y*(k/(1-k))
    M = J-C-C.transpose()
    # Re-expand independently after subtracting the lower quadratic.
    U = G-X*k
    H = X.transpose()*B*G - X.transpose()*B*X*k - U.transpose()*B*U*(1/(1-k))
    assert M == J-H-H.transpose()
    assert M == M.transpose()
    return M


def psd(M):
    # Positive scalar changes preserve inertia. Compute det(tI+M).
    # Nonnegative coefficients imply positivity at every positive t.
    # Real symmetry then excludes a negative eigenvalue.
    A, denominator = M.numer_denom()
    assert denominator > 0 and A == A.transpose()
    cp = list((-A).charpoly())
    assert cp[-1] == 1 and len(cp) == M.nrows()+1
    assert all(x >= 0 for x in cp), "negative characteristic coefficient"
    zeros = next(i for i,x in enumerate(cp) if x)
    assert all(x > 0 for x in cp[zeros:])
    return M.nrows()-zeros, max(int(x.bit_length()) for x in cp)


def rowcheck(row):
    n = row["n"]
    h, k, d = map(rat, (row["h"], row["kappa"], row["d"]))
    opt, slow, osc = target(n, h, k)
    assert d*opt == 1
    which = "fast" if osc>slow else ("slow" if slow>osc else "tie")
    assert row["branch"] == which
    weights = row["weights"]
    M = matrices(n, h, k, d, weights)
    rank, bits = psd(M)
    assert 0 < rank < n+2
    samples = [(None,osc)]
    if 1-k*h > 0:
        samples.append((slow,slow))
    for tau, val in samples:
        v, slack = primal(n,h,k,tau,val)
        if val == opt:
            assert M*v == Matrix(n+2,1)
            assert all(slack[i][j] == 0 for i,j,_ in weights)
    return rank, bits, sum(len(weights) for _,val in samples if val==opt), len(samples)*(n+2)**2


def main():
    ap = ArgumentParser()
    ap.add_argument("base", type=Path, help="directory with the unmodified THG archive contents")
    ap.add_argument("--test", type=int, nargs="+", help="optional zero-based row numbers")
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    root = args.base/"results"
    records = list(map(json.loads, gzip.open(root/"grid.jsonl.gz","rt")))
    assert len(records) == 678
    subset = args.test if args.test else list(range(len(records)))
    extras = [] if args.test else sorted((root/"rational").glob("*.json"))
    entries = [(str(i),records[i]) for i in subset] + [(p.stem,json.loads(p.read_bytes())) for p in extras]
    stats = dict(branches=Counter(), ranks=Counter(), directed_edges=0, primal_slacks=0,
                 active_checks=0, max_charpoly_bits=0, rows=0, extra_files=len(extras))
    rows = []
    t = time.perf_counter()
    for count, (name,r) in enumerate(entries):
        rank, bits, active, slacks = rowcheck(r)
        rows.append((name, rank, bits, active, slacks))
        stats["ranks"][rank] += 1
        stats["branches"][r["branch"]] += 1
        stats["directed_edges"] += len(r["weights"])
        stats["primal_slacks"] += slacks
        stats["active_checks"] += active
        stats["max_charpoly_bits"] = max(bits,stats["max_charpoly_bits"])
        stats["rows"] += 1
        if args.test or (count+1) % 25 == 0:
            print(f"Checked {count+1} through {name}. Rank {rank}, max bits {bits}, elapsed {time.perf_counter()-t:.2f}s", flush=True)
    if not args.test:
        assert len(extras) == 16
        stats["distinct_grid"] = len({(r["n"],rat(r["h"]),rat(r["kappa"])) for r in records})
        assert stats["distinct_grid"] == 677
        assert sum(len(r["weights"]) for r in records)==73818
        stats["grid_ranks"] = Counter(e[1] for e in rows[:678])
        stats["grid_branches"] = Counter(x["branch"] for x in records)
        stats["grid_sha256"] = sha256((root/"grid.jsonl.gz").read_bytes()).hexdigest()
    print(json.dumps(stats,indent=2,sort_keys=True))
    if args.out:
        args.out.write_text(json.dumps(dict(summary=stats, rows=rows,
            columns=["key","rank","max_charpoly_bits","active_checks","primal_slacks"]),
            indent=2,sort_keys=True)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
