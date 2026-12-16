"""Challenge the *stronger* convexity statement on the maximum entropy reduction.
For fixed marginals the measured tables provide linear coordinates. This computes
the largest ratio of the measured and quantum Hessians on this reduced model.
"""
from gibbs import design,gibbs
from cqc import *
import json
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
def score(v,n):
    P=design(n)
    h=np.einsum('i,ijk->jk',v,P)
    w,U=np.linalg.eigh(h)
    e=np.exp(w-w[-1]);e/=e.sum()
    d=w[:,None]-w
    L=np.divide(e[:,None]-e,d,out=(e[:,None]+e)*.5,where=abs(d)>1.e-6)
    Z=U.conj().T@P@U
    x=Z.diagonal(axis1=1,axis2=2)@e
    K=((Z*L).reshape(len(P),-1)@Z.reshape(len(P),-1).conj().T-np.outer(x,x.conj())).real
    k=n*n+2
    D=K[k:,k:]-K[k:,:k]@np.linalg.solve(K[:k,:k],K[:k,k:])
    r=(U*e)@U.conj().T
    F=np.zeros_like(D)
    b=P[k:k+n-1].diagonal(axis1=1,axis2=2).real
    for j,A in enumerate([np.eye(2*n),basis(2,n)]):
        u=(abs(A.conj().T@U)**2)@e
        q=j*(n-1)
        F[q:q+n-1,q:q+n-1]=(b/u)@b.T/16.
    R=np.linalg.cholesky(F)
    return float(np.linalg.eigvalsh(R.T@D@R)[-1]),r
def trial(job):
    n,seed=job
    rng=np.random.default_rng(seed)
    z=rng.normal(size=len(design(n)))*rng.uniform(.18,.8)
    if seed%3==1:
        z[:3]*=.02
        z[3:n*n+2]*=.01
    elif seed%3==2:
        A=proj(ket(n))+proj(unit([0]+[1]*(n-1)))
        z+=1.1*np.einsum('ijk,kj->i',design(n),np.kron(I2,A)).real
    def cost(v):return -score(v,n)[0]+1.e-6*np.dot(v,v)
    o=minimize(cost,z,method='L-BFGS-B',bounds=[(-1.5,1.5)]*len(z),options=dict(ftol=1.e-13,maxiter=130))
    s,r=score(o.x,n)
    return dict(seed=seed,n=n,score=float(s),v=o.x.tolist(),**info(r))
if __name__=='__main__':
    with ProcessPoolExecutor(4) as pool,open('results/gibbs-curvature.jsonl','w') as f:
        for n,N in [(3,26),(2,8),(4,6)]:
            vals=list(pool.map(trial,[(n,75125+i) for i in range(N)]))
            for d in vals:print(json.dumps(d),file=f,flush=True)
            y=max(vals,key=lambda z:z['score'])
            print(n,y,flush=True)
