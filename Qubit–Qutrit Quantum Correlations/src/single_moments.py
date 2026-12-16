"""S3-invariant matrix moment lower bound for one binary projection.
The solver is for discovery only. All marginal, moment and chord
quantities are dimensionless; K is normalized with singleton score 1.
"""
import numpy as np
import cvxpy as cp
from itertools import permutations
import time
from binary_odd import u,wt,k
I=np.eye(3)
E=np.ones((3,3))/3
Pi=I-E
def matvec(X):
    return cp.reshape(X,(9,1),order='C')

def bound(p,x,z,q1=1/np.sqrt(3.),verbose=False,split=False):
    # B_ij=< beta f_i f_j > with f0=1. K_i = <K f_i>.
    B={}
    cons=[]
    for i in range(4):
        for j in range(i,4):
            m=cp.Variable((3,3),symmetric=True)
            B[i,j]=B[j,i]=m
            cons.append(cp.trace(E@m)==p*cp.trace(m))
    cons.append(cp.bmat([[B[i,j] for j in range(4)] for i in range(4)])>>0)
    cons.append(cp.trace(B[0,0])==1)
    K=[cp.Variable((3,3),symmetric=True) for i in range(4)]
    for i in range(4):
        cons.extend([cp.trace(K[i])==p*cp.trace(B[0,i]),cp.trace(Pi@K[i])==0])
        for j in range(3):
            cons.append(K[i][j,j]==B[i,j+1][j,j])
    for a in [(1,0,2),(1,2,0)]:
        v=[0]+[i+1 for i in a]
        L=I[:,list(a)]
        for i in range(4):
            cons.append(K[v[i]]==L@K[i]@L.T)
            for j in range(i,4):
                cons.append(B[v[i],v[j]]==L@B[i,j]@L.T)
    def gram(t):
        def b(Y):
            return (.5+t*.5)*cp.kron(Y,I)+(.5-t*.5)*cp.kron(I,Y)
        return cp.bmat([[b(B[i,j]) for j in range(4)] for i in range(4)])
    def form(M,D):
        t=cp.Variable()
        cons.append(cp.bmat([[M,D],[D.T,cp.reshape(t,(1,1),order='C')]])>>0)
        return t
    v=cp.vstack([matvec(d) for d in K])
    lost=form(gram(q1),v)-sum(K[i+1][i,i] for i in range(3))
    # Build the matrix-valued quadrature. Factorization of the two
    # features reduces to two 36 by 36 matrix-fractional terms.
    x=np.asarray(x);z=np.asarray(z)
    roots=z/(1.-np.outer(u*u,x*x))
    T=roots.T@(wt[:,None]*roots)
    a,U=np.linalg.eigh(T)
    W=(np.sqrt(a.clip(0))[:,None]*U.T)
    C=gram(0.)
    ds=[]
    for y in W:
        l=[]
        for i in range(4):
            t=B[0,i]
            h=x[1]*t+(x[0]-x[1])*K[i]
            A=(t+h)/2;D=(t-h)/2
            V=(A@((1-x[0])*y[0]*E+(1-x[1])*y[1]*Pi)
                -((1+x[0])*y[0]*E+(1+x[1])*y[1]*Pi)@D)/(x[0]-x[1])
            l.append(V)
        ds.append(l)
    def cost(sign):
        proj=lambda d:(d+sign*d.T)*.5
        return sum(form(C,cp.vstack([matvec(proj(d)) for d in l])) for l in ds)
    H=cost(1)
    S=cost(-1)
    target=cp.maximum(H,S) if split else cp.maximum(H,.5*(H+S))
    pr=cp.Problem(cp.Minimize(lost+target),cons)
    result=pr.solve(solver='CLARABEL',verbose=verbose)
    v=np.array([p,1-p])
    den=(x[0]-x[1])**2
    e=(k(x@v,z@v)-k(x,z)@v)/den
    return dict(p=float(p),x=x.tolist(),z=z.tolist(),status=pr.status,estimate=float(result),
             L=float(lost.value),H=float(H.value),S=float(S.value),minusE=float(e),ratio=float(result/e),
             f2=[float(np.trace(B[i,i].value)) for i in range(1,4)])
def examples():
    return [(.5,[.45,.55],[.55,.45]),(.5,[.05,.15],[.15,.05]),
      (.004,[.9824,.6095],[.0576,.395]),(.3,[.98,.46],[-.03,.3]),
      (.02,[.964,.46],[-.003,.03]),(.33,[.005,.967],[.97,.01]),
      (.05,[.85,.4],[.01,.4]),(.3,[.72,.2],[.2,.72])]
if __name__=='__main__':
    import json, argparse
    pa=argparse.ArgumentParser()
    pa.add_argument('--split',action='store_true')
    pa.add_argument('--out',default='results/single-moments.jsonl')
    a=pa.parse_args()
    start=time.monotonic()
    with open(a.out,'w') as f:
        for v in examples():
            g=bound(*v,split=a.split)
            print(json.dumps(g),file=f,flush=True)
            print(g['status'],g['p'],g['ratio'],g['minusE'],g['L'],round(time.monotonic()-start,1),flush=True)
