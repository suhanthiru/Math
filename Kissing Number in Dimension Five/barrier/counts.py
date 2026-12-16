"""Build exact integral-shell moments. CVXPY/Clarabel followed by rational repair."""
import cvxpy as cp
import numpy as np
import scipy.sparse as sp
import itertools as it
import json
from fractions import Fraction as Q
from pathlib import Path
import math
def gen(seed, size):
    rng=np.random.default_rng(seed)
    C=[]
    for _ in range(size):
        u,v=rng.integers(1,5),rng.integers(0,5)
        if not 4<=u+v<=6:continue
        z=rng.choice([11,12,13,14,14,14])
        f=rng.multinomial(43-z-u-v,np.array([4.5,6.7,5.3,5.3,2.2])/24)
        C.append([u,v,*f,z])
    return np.unique(C,axis=0)

grid=[-.79,-.74,-.42,-.25,-.15,0,.12,.5]
t=np.array(grid)
n=len(grid)
triples=[abc for abc in it.combinations_with_replacement(range(n),3)
         for x,y,z in [t[list(abc)]] if 1+2*x*y*z-x*x-y*y-z*z>1e-6]
m=len(triples)
i,j,k,r=np.array([(*p,h) for h,abc in enumerate(triples)
                  for p in sorted(set(it.permutations(abc)))]).T
x,y,z=t[i],t[j],t[k]
w=(z-x*y)/np.sqrt((1-x**2)*(1-y**2))
def mat(v):
    return sp.coo_matrix((v,(i*n+j,r)),shape=(n*n,m)).tocsr()

def run(C):
    b=cp.Variable(m,nonneg=True)
    hist=cp.Variable(len(C),nonneg=True)
    mar=cp.Variable()
    mu=C.T@hist
    D=cp.diag(mu)
    p,l=np.triu_indices(n)
    H=(C[:,p]*C[:,l]-C[:,p]*(l==p)).T
    B=mat(0*w+1)[p*n+l].toarray()
    con=[cp.sum(hist)==1, B@b==H@hist]
    u0,u1=w*0+1,2*w
    g0,g1=t*0+1,t
    for deg in range(1,23):
        con+=[D+cp.reshape(mat(u1/(deg+1))@b,(n,n),order='C')>>mar*np.eye(n)]
        u0,u1=u1,2*w*u1-u0
    for deg in range(1,45):
        con+=[1+g1@mu>=mar]
        g0,g1=g1,((2*deg+3)*t*g1-deg*g0)/(deg+3)
    prob=cp.Problem(cp.Maximize(mar),con)
    print("supports",m,len(C),flush=True)
    prob.solve(solver='CLARABEL',max_iter=70)
    print(prob.status,mar.value,prob.solver_stats.solve_time,flush=True)
    if mar.value is None or mar.value<=0:return
    # Rescale arbitrary positive weights then repair B b = H hist over Q.
    print(mu.value)
    A=np.concatenate((B,-H),axis=1).astype(np.int64)
    vals=np.concatenate((b.value,hist.value))
    h=np.rint(vals*1.e10).astype(np.int64)
    import scipy.linalg as la
    piv=la.qr(A*vals,mode='economic',pivoting=True)[2][:len(p)]
    V=np.column_stack((A[:,piv], -A@h))
    M=[list(map(Q,map(int,row))) for row in V]
    for col in range(len(M)):
        idx=next(i for i in range(col,len(M)) if M[i][col])
        M[col],M[idx]=M[idx],M[col]
        M[col]=[x/M[col][col] for x in M[col]]
        for ii,row in enumerate(M):
            if ii!=col and row[col]:
                M[ii]=[x-y*row[col] for x,y in zip(row,M[col])]
    exact=list(map(Q,map(int,h)))
    for row,idx in zip(M,piv):exact[idx]+=row[-1]
    assert min(exact)>=0
    d=math.lcm(*(e.denominator for e in exact))
    v=[int(t*d) for t in exact]
    assert all(x==0 for x in A.astype(object)@v)
    out=dict(N=44,grid=grid,triples=[[*abc,w] for abc,w in zip(triples,v) if w],
             hist=[[*c,w] for c,w in zip(C.tolist(),v[m:]) if w])
    Path(__file__).with_name('new_counts44.json').write_text(json.dumps(out))
    print('written')
    return True

if __name__=='__main__':
    for size in (1200,4500,18000):
        if run(gen(42,size)):break

