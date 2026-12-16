"""Reconstruct the three-step primitive certificate in Appendix B.

Run at the repository root, with the optional numerical dependencies.
The solver locates a candidate face. All claims about the reconstructed
weights and squares use exact rational arithmetic. The published proof
can also be checked independently with python -S src/primitive_check.py.
"""
import json
from itertools import permutations
from pathlib import Path

import cvxpy as cp
import numpy as np
import sympy as sp

Q = sp.Rational


def model(steps, k):
    """Build the flow equations and the residual matrix on the gradients."""
    n = len(steps)
    E = [sp.eye(n+1)[:, i] for i in range(n+1)]
    # Translation invariance removes x_0 from the telescoped expression.
    X = [sp.zeros(n+1, 1)]
    A = [Q(1)]
    weights = []
    for j, h in enumerate(steps):
        X.append(X[-1]-h*E[j])
        A.append(A[-1]/(1-k*h))
        weights.append(h*A[-1])
    sigma = sum(weights)
    target = sp.Matrix([(1-k)*a for a in weights]+[-(1-k)*sigma])
    L = sp.diag(*([-b*(a-1) for a, b in zip(steps, weights, strict=True)]
                  + [-sigma*(1+sigma)]))
    # Normalizing the terminal gradient of the Huber example to 1 gives
    # this trajectory. A PSD residual must annihilate it at equality.
    t = sp.Matrix([A[-1]/u for u in A])
    pairs = list(permutations(range(n+1), 2))
    w = sp.symbols(f"w:{len(pairs)}")
    flow = sp.zeros(n+1, 1)
    for z, (i, j) in zip(w, pairs, strict=True):
        flow += z*(E[i]-E[j])
        dx = X[i]-X[j]
        m = E[i]-E[j]-k*dx
        L += z*(dx*E[j].T+E[j]*dx.T+k*dx*dx.T+m*m.T/(1-k))
    mat, c = sp.linear_eq_to_matrix(list(flow-target)+list(L*t), w)
    return pairs, w, mat, c, L, t, sigma


def numerics(w, mat, c, L):
    """Maximize a common margin, allowing for a singular optimal face."""
    def arr(m):
        return np.asarray(m, dtype=float)

    # Deleting the first coordinate gives a complement to span(t).
    coeff = [arr(L.diff(z)[1:, 1:]) for z in w]
    x = cp.Variable(len(w), nonneg=True)
    margin = cp.Variable()
    M = arr(L.subs(dict.fromkeys(w, 0))[1:, 1:]) + sum(
        x[i]*B for i, B in enumerate(coeff))
    prob = cp.Problem(cp.Maximize(margin),
                      [arr(mat)@x == arr(c).ravel(), x >= margin,
                       M >> margin*np.eye(M.shape[0])])
    prob.solve(solver="CLARABEL")
    if x.value is None or prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        raise RuntimeError(f"Search failed with status {prob.status}")
    return prob.status, float(margin.value), x.value


def squares(Z):
    """Rational symmetric elimination. Zero pivots must give zero rows."""
    out = []
    assert Z == Z.T
    for i in range(Z.rows):
        pivot = Z[i, i]
        if pivot == 0:
            assert Z[i, :] == sp.zeros(1, Z.cols)
            continue
        assert pivot > 0
        row = [str(sp.cancel(Z[i, j]/pivot)) for j in range(Z.cols)]
        out.append([str(pivot), row])
        Z = Z - Z[:, i]*Z[i, :]/pivot
    assert Z == sp.zeros(Z.rows)
    return out


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    k = Q(1, 4)
    h = [Q(52, 45), Q(53, 32), Q(52, 45)]
    pairs, w, mat, c, L, t, sigma = model(h, k)
    assert list(t) == [Q(27, 8), Q(12, 5), Q(45, 32), Q(1)]
    assert sigma == Q(19, 2)
    rows = list(next(iter(sp.linsolve((mat, c), w))))
    free = [z for z in w if any(z in r.free_symbols for r in rows)]
    status, margin, x = numerics(w, mat, c, L)
    data = dict(solver="CLARABEL", status=status, margin=margin,
                weights=[[i, j, float(z)] for (i, j), z in zip(pairs, x, strict=True)])
    path = Path("results/numerical/primitive_search.json")
    path.write_text(json.dumps(data, indent=2, allow_nan=False)+"\n",
                    encoding="utf-8", newline="\n")
    print("Floating-point result:", status, "margin", margin)

    # Only round free coordinates. This tentative denominator was chosen
    # from the numerical values. No rounding tolerance enters the proof.
    subs = {z: Q(round(float(x[w.index(z)])*10), 10) for z in free}
    sol = [sp.factor(row.subs(subs)) for row in rows]
    assert min(sol) >= 0 and mat*sp.Matrix(sol) == c
    Z = L.subs(dict(zip(w, sol, strict=True)))
    assert Z*t == sp.zeros(len(t), 1)
    proof = dict(steps=list(map(str, h)), kappa=str(k),
                 weights=[[i, j, str(z)] for (i, j), z in zip(pairs, sol, strict=True) if z],
                 squares=squares(Z))
    saved = json.loads(Path("results/primitive.json").read_text(encoding="utf-8-sig"))
    assert proof == saved, "Another exact solution was found. Compare the solutions."
    print("Reconstructed the saved certificate exactly from", len(free),
          "free coordinates. Residual rank:", len(proof["squares"]))


if __name__ == "__main__":
    main()
