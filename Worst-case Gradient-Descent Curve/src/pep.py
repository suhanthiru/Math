"""Numerical exploration only. No floating-point solution is a certificate.

Run python src/pep.py --help. The 'raw' model uses the original THG
inequalities. 'scaled' changes the basis and removes a common quadratic,
which matters when the exact squared optimum is extremely small.
"""
import argparse
import csv
import json
import warnings
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy.sparse import csr_matrix

from target import bracket, branches, check_examples


def sym(a, b):
    return (np.outer(a, b) + np.outer(b, a))/2


def data(n, h, k, model):
    """Return matrices for tr(M_ij G)+D_ij v >= 0, the radius, and objective."""
    if not (0 <= k < 1 and 0 <= h <= 2):
        raise ValueError("k=1 is analytically degenerate")
    d = n+2
    eye = np.eye(d)
    star = n+1
    zero = np.zeros(d)
    c = max(abs(1-h), abs(1-k*h))
    scales = c**np.arange(n+1)
    x = [eye[0]]
    g, y, u = [], [], []
    for i in range(n+1):
        if model == 'raw':
            g.append(eye[i+1])
        else:
            # y=(x-g)/(1-k), u=(g-kx)/(1-k), with the minimizer at 0.
            y.append(scales[i]*eye[i+1])
            u.append(x[i]-y[i])
            g.append(x[i]-(1-k)*y[i])
        x.append(x[i]-h*g[i])
    x[star] = zero
    g.append(zero)
    y.append(zero)
    u.append(zero)
    fv = np.vstack((np.eye(n+1), np.zeros(n+1)))
    if model == 'scaled':
        # v_i * scale_i^2 = (f_i-||g_i||^2/2)/(1-k) - k||y_i||^2/2
        fv *= scales**2
    edges = [(i,j) for i in range(d) for j in range(d) if i != j]
    M, D = [], []
    for i,j in edges:
        if model == 'raw':
            dx, dg = x[i]-x[j], g[i]-g[j]
            m = -2*sym(g[j], dx)-sym(dg, dg)-k/(1-k)*sym(dx-dg, dx-dg)
            scale = 1.
        else:
            m = -2*sym(u[j], y[i]-y[j])
            scale = scales[min(i,j)]**2
        M.append(m/scale)
        D.append(2*(fv[i]-fv[j])/scale)
    factor = (scales[n] if model == 'scaled' else 1.)**2
    return edges, np.stack(M), np.stack(D), sym(x[0],x[0]), sym(g[n],g[n])/factor, factor


def solve(n, h, k, model='scaled', solver='CLARABEL', dump=None):
    h, k = float(h), float(k)
    edges, M, D, R, O, factor = data(n,h,k,model)
    dim = n+2
    G, v = cp.Variable((dim,dim), symmetric=True), cp.Variable(n+1)
    psd = G >> 0
    radius = cp.sum(cp.multiply(R,G)) <= 1
    mats = csr_matrix(M.reshape(len(edges),-1))
    interp = mats @ cp.vec(G,order='C') + csr_matrix(D) @ v >= 0
    prob = cp.Problem(cp.Maximize(cp.sum(cp.multiply(O,G))), [radius, interp, psd])
    kwargs = {'CLARABEL': dict(tol_gap_abs=2e-10, tol_gap_rel=2e-10, tol_feas=2e-10,
                               max_iter=300),
              'CVXOPT': dict(abstol=1e-9, reltol=1e-9, feastol=1e-9, max_iters=250,
                             kktsolver='robust'),
              'SCS': dict(eps=1e-7, max_iters=200000)}
    with warnings.catch_warnings(record=True) as msgs:
        warnings.simplefilter('always')
        prob.solve(solver=solver, **kwargs[solver])
    if G.value is None:
        raise RuntimeError(prob.status)
    g, values = G.value, v.value
    lam, t = interp.dual_value, float(radius.dual_value)
    Z = t*R - O - np.einsum('i,ijk->jk', lam,M)
    s = np.einsum('ijk,jk->i',M,g) + D @ values
    prim = float(np.sum(O*g))
    a,c = branches(n,h,k)
    target = max(a,c)**2
    record = dict(n=n,kappa=k,h=h,model=model,solver=solver,status=prob.status,
                  warning=' | '.join(str(w.message)[:100] for w in msgs),
                  target_sq=target, primal_sq=prim*factor, dual_sq=t*factor,
                  rel_err=prim*factor/target-1, rel_gap=(t-prim)*factor/target,
                  min_gram=np.linalg.eigvalsh(g)[0], min_interp=s.min(),
                  radius_violation=max(0.,g[0,0]-1), min_lambda=lam.min(),
                  dual_value_res=np.max(abs(lam@D)), min_dual_eig=np.linalg.eigvalsh(Z)[0],
                  dual_matrix_res=np.linalg.norm(Z-psd.dual_value,'fro'),
                  scaled_target=target/factor)
    if dump:
        dump.write_text(json.dumps(dict(info=record, edges=edges, G=g.tolist(),
                           values=values.tolist(), multiplier=lam.tolist(), radius_dual=t,
                           slack_matrix=Z.tolist(), objective_scale=factor),indent=2)+'\n')
    return record


def cases(mode):
    for n in [1,2,3]:
        for k in [Q(0), Q(1,4)]:
            for h in [Q(6,5), Q(3,2), Q(8,5)]:
                yield n,h,k,'rational'
    if mode == 'small':
        return
    for n in ([1,2,3,5,8] if mode == 'quick' else [1,2,3,4,5,7,9,12,15,20]):
        for k in ([Q(0),Q(1,5),Q(3,4)] if mode == 'quick' else
                  [Q(0), Q(1,10**6), Q(1,12), Q(1,3), Q(2,3), Q(9,10), Q(999,1000)]):
            lo,hi = bracket(n,k,60)
            mid = (lo+hi)/2
            delta = min(mid-1,2/(1+k)-mid)
            for t in [-Q(1,3), -Q(1,10**5), 0, Q(1,10**5), Q(1,3)]:
                yield n,mid+t*delta,k,'switch'
            if mode == 'full':
                for h in [Q(1,10000),Q(1),2/(1+k),Q(19999,10000)]:
                    yield n,h,k,'edge'
                if k > Q(1,2):
                    yield n,1/k,k,'p=0'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode',choices=['small','quick','full'],default='small')
    parser.add_argument('--model',choices=['raw','scaled','both'],default='both')
    parser.add_argument('--solver',choices=['CLARABEL','CVXOPT','SCS'],default='CLARABEL')
    parser.add_argument('--out',type=Path,default=Path('results/numerical'))
    args = parser.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    models = ['raw','scaled'] if args.model=='both' else [args.model]
    base = f'{args.mode}_{args.solver}_{args.model}'
    failed, good = [], []
    with (out/(base+'.csv')).open('w',newline='') as fp:
        writer = None
        for index,(n,h,k,kind) in enumerate(cases(args.mode)):
            if kind == 'rational':
                check_examples(n,h,k)
            for model in models:
                dump = out/f'{base}_{index:03d}_{model}.json' if args.mode=='small' else None
                try:
                    rec = solve(n,h,k,model,args.solver,dump)
                except (cp.error.SolverError, RuntimeError, ValueError) as exc:
                    failed.append([index,n,str(h),str(k),model,str(exc)])
                    continue
                rec.update(index=index,kind=kind,h_rational=str(h),k_rational=str(k))
                if writer is None:
                    writer = csv.DictWriter(fp,fieldnames=list(rec))
                    writer.writeheader()
                writer.writerow(rec)
                fp.flush()
                good.append(rec)
                if args.mode=='small':
                    print(n,k,h,model,rec['status'],f"estimated rel. error {rec['rel_err']:+.3g}")
    (out/(base+'_failures.json')).write_text(json.dumps(failed,indent=2)+'\n')
    print('Floating-point estimates only:',len(good),'solved,',len(failed),'failures')
    if good:
        print('Max apparent relative excess in squared norm:',max(r['rel_err'] for r in good))
        print('Max |relative error|:',max(abs(r['rel_err']) for r in good))
    else:
        raise RuntimeError('All solver runs failed')


if __name__=='__main__':
    main()
