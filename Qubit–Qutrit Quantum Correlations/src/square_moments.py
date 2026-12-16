"""Discovery SDP for the one-binary problem.
Include moments of sqrt(beta) to impose the Wigner-Yanase or Simpson
bound on the metric and noncommuting moments of the full R observable.
No sign conclusion for CQC follows from an unsuccessful relaxation.
"""
from fixed_shape import I,P,Pi,sym,sk
from binary_odd import u,wt,k
import numpy as np
import cvxpy as cp
import time,json,argparse
from concurrent.futures import ProcessPoolExecutor
from single_moments import examples
G=sym.reshape(6,3,3)
def vec(M):return cp.reshape(M,(9,1),order='C')
def converter(proc):
    return np.stack([proc(x,y).ravel() for x in G for y in G],axis=1)
sqrtbeta=converter(lambda x,y:x@y)
cross=converter(lambda x,y:sym@np.kron(x,y)@sym.T)
def mapto(A,R,n):
    return cp.reshape(A@cp.reshape(R,(36,),order='C'),(n,n),order='C')
def solve(p,x,z,mode="s",split=False,detail=False):
    x=np.array(x);z=np.array(z)
    d=x[0]-x[1];Y=np.array([p,1.-p])
    theta=1/3 if mode[0]=='s' else .5
    f=4
    B,K,S,C={},{},{},{}
    cond=[]
    for i in range(f):
        for j in range(i,f):
            y=cp.Variable((6,6),symmetric=True)
            S[i,j]=S[j,i]=y
            a=cp.Variable((3,3),symmetric=True)
            B[i,j]=B[j,i]=a
            cond.extend([a==mapto(sqrtbeta,y,3),cp.trace(a@P)==p*cp.trace(a)])
            C[i,j]=C[j,i]=mapto(cross,y,6)
    def blk(M):
        return cp.bmat([[M[i,j] for j in range(f)] for i in range(f)])
    cond.extend([blk(S)>>0,cp.trace(B[0,0])==1])
    if 'c' in mode:
        cond.append(blk(C)>>0)
    for i in range(f):
        K[i]=cp.Variable((3,3),symmetric=True)
        cond.extend([cp.trace(K[i])==p*cp.trace(B[0,i]),cp.trace(Pi@K[i])==0,
                    cp.diag(K[i])==cp.hstack([B[i,j+1][j,j] for j in range(3)])])
    for a in [(1,0,2),(1,2,0)]:
        v=[0]+[i+1 for i in a]
        L=I[:,list(a)]
        M=np.rint(sym@np.kron(L,L)@sym.T)
        for i in range(f):
            cond.append(K[v[i]]==L@K[i]@L.T)
            for j in range(i,f):
                cond.append(S[v[i],v[j]]==M@S[i,j]@M.T)
    if 'p' in mode:
        Z=B[0,0]
        A=x[1]*Z+d*K[0]
        cond.extend([Z+A>>0,Z-A>>0])
        for j in range(1,f):
            cond.append((1-x[1]**2)*Z-2*x[1]*d*B[0,j]-d*d*B[j,j]>>0)
    def gram(R):
        return blk({(i,j):R@cp.kron(B[i,j],I)@R.T for i in range(f) for j in range(f)})
    H=gram(sym);T=gram(sk)
    def val(M,l,R):
        r=cp.vstack([R@vec(y) for y in l])
        a=cp.Variable((1,1))
        cond.append(cp.bmat([[M,r],[r.T,a]])>>0)
        return a[0,0]
    var=sum(K[j+1][j,j] for j in range(3))
    L=val((1-theta)*H+theta*blk(C),[K[i] for i in range(f)],sym)-var
    if 'b' in mode:
        for a in (.25,.5,2/3,.8,.93):
            cond.append(L>=a*p*(1-p)-a/(3-2*a)*(var-p**2))
    U=z/(1.-np.outer(u*u,x*x))
    a,V=np.linalg.eigh(U.T@(wt[:,None]*U))
    A=Bsk=0
    for e in np.sqrt(a.clip(0))[:,None]*V.T:
        Y1=(1-x[0])*e[0]*P+(1-x[1])*e[1]*Pi
        Y2=(1+x[0])*e[0]*P+(1+x[1])*e[1]*Pi
        l=[]
        for i in range(f):
            b=B[0,i]
            h=x[1]*b+d*K[i]
            l.append(((b+h)@Y1-Y2@(b-h))/(2*d))
        A+=val(H,l,sym)
        Bsk+=val(T,l,sk)
    cost=cp.maximum(A,Bsk if split else .5*(A+Bsk))
    pr=cp.Problem(cp.Minimize(L+cost),cond)
    res=pr.solve(solver="CLARABEL",verbose=False,max_iter=300,tol_gap_abs=2.e-9,tol_feas=2.e-9)
    e=(k(x@Y,z@Y)-k(x,z)@Y)/d**2
    row=dict(p=p,x=x.tolist(),z=z.tolist(),status=pr.status,result=res,e=e,
                ratio=res/e,L=L.value,A=A.value,Bsk=Bsk.value,V=var.value,
                m2=float(np.trace(B[1,1].value)),mode=mode,split=split)
    if detail:
        row["B"]=[B[0,i].value.tolist() for i in range(f)]+[B[1,j].value.tolist() for j in (1,2)]
        row["K"]=[K[0].value.tolist(),K[1].value.tolist()]
    return row
def run(job):
    try: return solve(*job)
    except Exception as e:return dict(error=str(e),params=job)
def main():
    pa=argparse.ArgumentParser()
    pa.add_argument("--modes",nargs="+",default=["s","scpb"])
    pa.add_argument("--out",default="results/square-moments.jsonl")
    pa.add_argument("--workers",type=int,default=3)
    pa.add_argument("--split",action="store_true")
    a=pa.parse_args()
    rows=examples()+[(.01521,[.85864,.69964],[.13478,.24898]),(.18,[.05,.998],[.998,.001])]
    start=time.monotonic()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,"w") as f:
        jobs=[(p,x,z,mode,a.split,True) for mode in a.modes for p,x,z in rows]
        for y in pool.map(run,jobs):
            print(json.dumps(y),file=f,flush=True)
            print(y.get("mode"),y.get("p"),y.get("status",y.get("error")),y.get("ratio"),y.get("m2"),round(time.monotonic()-start,2),flush=True)
if __name__=="__main__":main()
