"""Recheck suspicious numerical estimates and recover exact small duals.

The floating point SDP is rerun only to supply candidates. A rational check
of those candidates and a separate coefficient match decide what is valid.
"""
import csv
from fractions import Fraction as Q
import json
from pathlib import Path

import cvxpy as cp
import numpy as np
import sympy as sp

from target import branches
from pep import data, solve
from certificate import make_dual

ROOT = Path("results/numerical")


def gram_check(G):
    """Symmetric exact unpivoted Schur complement test (zero pivots handled)."""
    a = [[(Q(G[i][j])+Q(G[j][i]))/2 for j in range(len(G))] for i in range(len(G))]
    for i in range(len(G)):
        z = a[i][i]
        if z < 0:
            return False,f"negative pivot at {i}"
        if z == 0:
            if any(a[i][i+1:]):
                return False,f"nonzero off-diagonal on null row at {i}"
            continue
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                a[j][k] -= a[i][j]*a[i][k]/z
    return True,"PSD"


def inspect_scaled(rec,h,k):
    """Exact interpolation on the symmetrized saved Gram entries.

    Use the original rational input h,k, with binary64 solver coordinates
    interpreted as exact dyadic numbers. No eigenvalue tolerance is used.
    """
    n = rec["info"]["n"]
    d = n+2
    G = [[(Q(rec['G'][i][j])+Q(rec['G'][j][i]))/2 for j in range(d)] for i in range(d)]
    c = max(abs(1-h),abs(1-k*h))
    s = [c**i for i in range(n+1)]+[Q(0)]
    f = [Q(z)*s[i]**2 for i,z in enumerate(rec['values'])] + [Q(0)]
    # dotx[j][l] is <x_j,e_l>. Coordinate e_0=x_0.
    dotx = [G[0]]
    for j in range(n):
        dotx.append([(1-h)*dotx[j][l]+h*(1-k)*s[j]*G[j+1][l] for l in range(d)])
    def uy(j,i):
        if i==n+1 or j==n+1:
            return Q(0)
        return s[i]*(dotx[j][i+1]-s[j]*G[j+1][i+1])
    def gap(i,j):
        return 2*(f[i]-f[j]-uy(j,i)+uy(j,j))/s[min(i,j)]**2
    sl,i,j = min((gap(i,j),i,j) for i in range(d) for j in range(d) if i!=j)
    # Compute the actual squared objective of these coordinates too.
    u = [(1-h)**n]+[h*(1-k)*s[i]*(1-h)**(n-1-i) for i in range(n)]+[-(1-k)*s[n]]
    val = sum(u[i]*G[i][j]*u[j] for i in range(d) for j in range(d))
    opt = max(branches(n,h,k))**2
    psd,why = gram_check(G)
    feasible = (G[0][0]<=1 and sl>=0 and psd)
    if feasible:
        assert val<=opt
    return dict(min_pair=[i,j],slack_as_fraction=str(sl),slack_display=float(sl),
                psd=psd,gram_check=why,feasible=feasible,radius_slack=str(1-G[0][0]),
                relative_excess_display=float(val/opt-1),exceeds=(val>opt))


def audit_grid():
    source = ROOT/'full_CLARABEL_scaled.csv'
    rows = list(csv.DictReader(source.open()))
    chosen = sorted(rows,key=lambda r: -float(r['rel_err']))[:5]
    out = []
    for r in chosen:
        n,h,k = int(r['n']),Q(r['h_rational']),Q(r['k_rational'])
        dest = ROOT/('rerun_'+r['index']+'.json')
        solve(n,h,k,'scaled','CLARABEL',dest)
        rec = json.loads(dest.read_text())
        check = inspect_scaled(rec,h,k)
        print('Rerun',r['index'],check['min_pair'],check['slack_display'],check['gram_check'],
              check['feasible'],flush=True)
        out.append(dict(h=str(h),kappa=str(k),index=r['index'],n=n,
                        grid_relative_excess=float(r['rel_err']),
                        rerun_relative_excess=rec['info']['rel_err'],**check))
    (ROOT/'audit.json').write_text(json.dumps(out,indent=2)+'\n')


def recover(n,h,k):
    """Restrict only the dual support and the direction of the PSD slack.

    The restricted problem is an LP over the coefficients of the original
    raw PEP dual. The analytic multipliers and optimal value are not used
    until after the rational reconstruction.
    """
    d = n+2
    edges,M,D,R,O,_ = data(n,float(h),float(k),'raw')
    inds = [t for t,(i,j) in enumerate(edges) if not (i<n and j==n+1)]
    edges = [edges[t] for t in inds]
    M,D = M[inds],D[inds]
    y = np.array([1.]+[-float(h)]*n+[-1.])
    vec = np.outer(y,y)
    lam = cp.Variable(len(edges),nonneg=True)
    tau = cp.Variable(nonneg=True)
    sig = cp.Variable(nonneg=True)
    objective = cp.Minimize(tau)
    cons = [D.T@lam==0,
            M.reshape(len(edges),-1).T@lam+sig*vec.ravel()==tau*R.ravel()-O.ravel()]
    problem = cp.Problem(objective,cons)
    problem.solve(solver='CLARABEL',tol_gap_abs=1e-10,tol_feas=1e-10,tol_gap_rel=1e-10)
    if tau.value is None:
        raise RuntimeError(problem.status)
    vals = list(lam.value)+[float(sig.value),float(tau.value)]
    # Reconstruct the entire system independently using exact symbolic polynomials.
    z = sp.symbols('z:'+str(d))
    f = sp.symbols('f:'+str(n+1))+(0,)
    x = [z[0]-h*sum(z[1:i+1]) for i in range(n+1)]+[0]
    g = list(z[1:])+[0]
    w = sp.symbols('w:'+str(len(vals)))
    form = w[-1]*z[0]**2-z[-1]**2-w[-2]*(x[n]-g[n])**2
    for wt,(i,j) in zip(w,edges):
        dx,dg = x[i]-x[j],g[i]-g[j]
        form -= wt*(2*(f[i]-f[j]-g[j]*dx)-dg**2-(k/(1-k))*(dx-dg)**2)
    A,b = sp.linear_eq_to_matrix(sp.Poly(form,*z,*f[:-1]).coeffs(),w)
    solution = sp.linsolve((A,b),w)
    vector = list(next(iter(solution)))
    # Choose rationals near the returned values for any free multipliers.
    free = set.union(*(v.free_symbols for v in vector))
    fixed = {u:sp.Rational(str(Q(float(vals[w.index(u)])).limit_denominator(1000))) for u in free}
    exact = [v.subs(fixed) for v in vector]
    assert all(v>=0 for v in exact)
    assert sp.expand(form.subs(dict(zip(w,exact)))) == 0
    assert A*sp.Matrix(exact)==b
    assert exact[-1]==max(branches(n,h,k))**2
    # Only now compare with the closed-form balanced certificate.
    dstar,formula,squares = make_dual(n,h,k,1-k*h,h)
    match = all(formula.get(e,Q(0))/dstar**2 == v for e,v in zip(edges,exact))
    assert len(squares)==1
    ss = squares[0][0]/(h*dstar**2)
    out = dict(n=n,h=str(h),kappa=str(k),edges=edges,solver_status=problem.status,
               raw_candidate=list(map(float,vals)),rank=A.rank(),unknowns=len(w),
               free=len(free),exact_multipliers=list(map(str,exact[:-2])),
               square_coefficient=str(exact[-2]),bound_sq=str(exact[-1]),
               identical_to_formula=(match and ss==exact[-2]),
               max_change=max(abs(float(a)-float(b)) for a,b in zip(exact,vals)))
    print("Recovered",n,h,k,out['free'],out['identical_to_formula'],out['max_change'],flush=True)
    return out


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    dest = Path('results/recovered.json')
    pairs = [(1,Q(4,3),Q(1,4)),(2,Q(3,2),Q(0)),(2,Q(4,3),Q(3,8))]
    dest.write_text(json.dumps([recover(*pair) for pair in pairs],indent=2)+'\n')
    audit_grid()
