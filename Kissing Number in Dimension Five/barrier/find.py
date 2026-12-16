"""Numerical search only. Use verify.py on the output."""
import itertools as it, sys, json
import numpy as np
import cvxpy as cp
import scipy.sparse as sp

def search(grid, N=43, d=22, cutoff=0.00001, target=None):
    t=np.array(grid,float)
    n=len(grid)
    triples=[abc for abc in it.combinations_with_replacement(range(n),3)
             for x,y,z in [t[list(abc)]] if 1+2*x*y*z-x*x-y*y-z*z>=cutoff]
    m=len(triples)
    i,j,k,r=np.array([(*p,h) for h,abc in enumerate(triples)
                      for p in sorted(set(it.permutations(abc)))]).T
    x,y,z=t[i],t[j],t[k]
    b=cp.Variable(m,nonneg=True)
    w=(z-x*y)/np.sqrt((1-x**2)*(1-y**2))
    def mat(v):
        M=sp.coo_matrix((v,(i*n+j,r)),shape=(n*n,m)).tocsr()
        return cp.reshape(M@b,(n,n),order='C')
    one=np.ones(len(x))
    B=mat(one)
    a=cp.sum(B,axis=1)/(N-2)
    mar=cp.Variable()
    D=cp.diag(a)
    P=np.eye(n)[:,:-1]-np.eye(n)[:,[-1]]
    L=np.linalg.qr(P)[0]
    con=[cp.sum(a)==N-1,a>=mar]
    # eliminate null vector of covariance
    h=cp.reshape(L.T@a,(n-1,1),order="C")
    con+=[cp.bmat([[L.T@(B+D)@L-mar*np.eye(n-1),h],[h.T,np.ones((1,1))]])>>0]
    if target is not None: con+=[mar>=target]
    u0,u1=one,2*w
    g0,g1=t*0+1,t
    for deg in range(1,d+1):
        con+=[D+mat(u1/(deg+1)) >> mar*np.eye(n)]
        u0,u1=u1,2*w*u1-u0
    for deg in range(1,2*d+1):
        con+=[1+g1@a>=mar]
        g0,g1=g1,((2*deg+3)*t*g1-deg*g0)/(deg+3)
    prob=cp.Problem(cp.Maximize(mar),con)
    print(n,m,N,grid,flush=True)
    prob.solve(solver='CLARABEL',max_iter=70,tol_gap_abs=1.e-8)
    print(prob.status,mar.value,prob.solver_stats.solve_time,flush=True)
    if b.value is None:return
    print(np.round(a.value,5),flush=True)
    if mar.value>0:
        out=dict(N=N,grid=grid,triples=[[*abc,round(1.e8*v)] for abc,v in zip(triples,b.value) if v>=0.5e-8])
        name="barrier/new_trial"+str(N)+"_"+str(n)+".json"
        with open(name,"w") as f: json.dump(out,f)

if __name__=="__main__":
    for s in sys.argv[2:]:
        if s[0]=='[': g=json.loads(s)
        else:
            d=int(s)
            g=[round(i/d,6) for i in range(-d+1,d//2+1)]
        search(g,float(sys.argv[1]))

