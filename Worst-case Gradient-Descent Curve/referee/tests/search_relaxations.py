"""Exploratory only. Search relaxations of the directed interpolation test."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import json
import numpy as np
import cvxpy as cp

def rate(n,h,k):
    p=1-h*k
    den=1+h*(1-k)*sum(p**i for i in range(n))
    return max(p**n/den,abs(1-h)**n)

def explore(n,h0,k0,with_co=False,restricted="local"):
    h,k=float(h0),float(k0)
    gamma=rate(n,h0,k0)
    m=n+2
    M=cp.Variable((m,m),symmetric=True)
    f=cp.Variable(n+1)
    t=cp.Variable()
    I=np.eye(m)
    zero=np.zeros(m)
    x=[I[0]]
    g=list(I[1:])+[zero]
    F=[f[i] for i in range(n+1)]+[0]
    for i in range(n):
        x.append(x[-1]-h*g[i])
    x.append(zero)
    def dot(u,v):
        return cp.sum(cp.multiply(np.outer(u,v),M))
    cons=[M-t*I>>0,M[0,0]<=1-t,M[-1,-1]>=float(gamma**2)+t]
    for i in range(m):
        for j in range(m):
            if i==j:
                continue
            dx=x[i]-x[j]
            dg=g[i]-g[j]
            if with_co and i<j:
                cons.append(dot(dx-dg,dg-k*dx)/(1-k)>=t)
            if max(i,j)<=n and abs(i-j)>1:
                if (restricted=="endpoints" and abs(i-j)==n) or restricted=="local" or (restricted=="forward" and i>j) or (
                   restricted=="backward" and i<j) or restricted==(i,j):
                    continue
            cons.append(2*(F[i]-F[j]-dot(g[j],dx))-dot(dg,dg)-k/(1-k)*dot(dx-dg,dx-dg)>=t)
    a=cp.Problem(cp.Maximize(t),cons)
    a.solve(solver="CLARABEL",tol_gap_abs=1e-10,tol_feas=1e-10,tol_gap_rel=1e-10)
    return dict(n=n,h=str(h0),k=str(k0),gamma=str(gamma),mode=restricted,
            co=with_co,status=a.status,margin=float(t.value),
            gram=M.value.tolist(),values=f.value.tolist())

if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("output",type=Path)
    a=ap.parse_args()
    out=[]
    for n,h,k in [(2,"4/3","3/8"),(3,"33/23","1/4"),(3,"10/7","1/4"),(3,"39/25","0"),
                  (3,"3/2","1/8"),(3,"3/2","2/15"),(3,"7/5","5/16"),(3,"4/3","3/7"),(4,"8/5","0"),(4,"53/33","0"),(5,"3/2","1/4")]:
        params=[(False,"local"),(False,"endpoints")]+[(True,t) for t in ("local","forward","backward")]
        if h=="33/23" or h=="39/25":
            params+=[(True,(i,j)) for i in range(n+1) for j in range(n+1) if abs(i-j)>1]
        for co,case in params:
            z=explore(n,Q(h),Q(k),co,case)
            out.append(z)
            print(n,h,k,co,case,round(z["margin"],10),flush=True)
    a.output.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
