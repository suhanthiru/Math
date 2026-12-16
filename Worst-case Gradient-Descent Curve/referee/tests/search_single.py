"""Numerical witnesses for one directed omission. Exact verification is separate."""
from search_relaxations import explore
from single_edge import audit
from argparse import ArgumentParser
from scipy.optimize import minimize
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
import json


def reduce(z,dim):
    n=z['n']
    co=z['co']
    h,k,gamma=map(lambda q:float(Q(q)),[z['h'],z['k'],z['gamma']])
    G=np.array(z['gram'])
    lamb,U=np.linalg.eigh(G)
    A=U[:,-dim:]*np.sqrt(np.maximum(lamb[-dim:],0))
    V=np.linalg.qr(A.T,mode='complete')[0]
    Y=A@V
    Y/=Y[0,0]
    f=np.array(z['values'])/(A[0]@A[0])
    y=np.array(z['rank2']) if 'rank2' in z else np.r_[Y[1:].ravel(),f,0.]
    i,j=map(np.array,zip(*[(i,j) for i in range(n+2) for j in range(n+2) if i!=j and (i,j)!=(n,n-2)]))
    dot=lambda u,v:np.sum(u*v,axis=-1)
    def test(y):
        e=np.zeros((n+2,dim),dtype=y.dtype)
        e[:-1]=y[:dim*(n+1)].reshape(n+1,dim)
        x=np.zeros_like(e);x[:-1,0]=1;x[1:-1]-=h*np.cumsum(e[:n],axis=0)
        f=np.r_[y[-n-2:-1],0.]
        dx=x[i]-x[j]; dg=e[i]-e[j]
        raw=2*(f[i]-f[j]-dot(e[j],dx))-dot(dg,dg)-k/(1-k)*dot(dx-dg,dx-dg)
        if co:
            a,b=x[n]-x[n-2],e[n]-e[n-2]
            raw=np.r_[raw,dot(a-b,b-k*a)/(1-k)]
        return np.r_[raw,dot(e[n],e[n])-gamma**2]-y[-1]
    res=minimize(lambda t:-t[-1],y,method="SLSQP",constraints=[dict(type="ineq",fun=test)],options={"ftol":2e-13,"maxiter":500})
    return res.x.tolist(),float(test(res.x).min()),bool(res.success)


def dots(a,b):return (a*b).sum(axis=-1)


def find(ini,E,h,k,step):
    B=len(E)
    if B==0:return
    A=h.numerator;H=h.denominator
    T=k.numerator;U=k.denominator-T
    n=E.shape[1]-1
    X=np.zeros((B,n+2,2),dtype=np.int64)
    X[:,0]=H*ini
    X[:,1:-1]=X[:,0:1]-A*np.cumsum(E[:,:n],axis=1)
    e=np.zeros_like(X);e[:,:-1]=E
    nnode=n+2
    DD=2*U*H**2
    # integer constraint f_i-f_j >= floor(L_ij*(step))+1 units of 1/step.
    y=X-H*e
    edges=[]
    for j in range(nnode):
        for i in range(nnode):
            if i==j or (i==n and j==n-2):continue
            a=X[:,i]-X[:,j];b=e[:,i]-e[:,j];d=y[:,i]-y[:,j]
            rhs=2*H*U*dots(a,e[:,j])+U*H**2*dots(b,b)+T*dots(d,d)
            low=(rhs*step)//DD+1
            edges.append((i,j,low))
    # longest paths of at most n+1 steps from zero. Test for positive cycles.
    dist=np.zeros((nnode,B),dtype=np.int64)
    for _ in range(nnode-1):
        for i,j,low in edges:
            np.maximum(dist[i],dist[j]+low,out=dist[i])
    ok=np.ones(B,dtype=bool)
    for i,j,low in edges:ok&=dist[i]>=dist[j]+low
    if not ok.any():return
    r=np.flatnonzero(ok)[0]
    return dict(start=ini[r].tolist(),gradients=E[r].tolist(),f=(dist[:,r]-dist[-1,r]).tolist(),scale=step)


def search(n,h,k,y,step,rad,seed):
    rng=np.random.default_rng(seed)
    p=1-Q(16,125)*h
    gamma=max(abs(1-h)**n,p**n/(p**n+h*sum(p**i for i in range(n))))
    P,Q0=gamma.numerator,gamma.denominator
    G=np.array(y[:2*(n+1)]).reshape(-1,2)
    base=np.vstack([[1.,0.],G])
    print("center",base.tolist(),flush=True)
    for m in range(1,rad+1):
        batch=4000
        t=rng.uniform(-np.pi/2,np.pi/2,size=batch)
        D=np.round(rng.uniform(max(1,m-1)*4,(m+1)*4,size=batch))
        t[:5]=0;D[:5]=np.arange(5)+(m-1)*4
        M=np.stack([D*np.cos(t),-D*np.sin(t),D*np.sin(t),D*np.cos(t)],axis=1).reshape((-1,2,2))
        gr=base@M
        gr[batch//2:]+=rng.uniform(-.7,.7,gr[batch//2:].shape)
        gr=np.rint(gr).astype(np.int64)
        X=gr[:,0]
        E=gr[:,1:]
        # A candidate filter only. Check integer sizes before using it.
        assert max(Q0**2*int(dots(E[:,-1],E[:,-1]).max()),
                   P**2*int(dots(X,X).max())) < 2**63
        margin=Q0**2*dots(E[:,-1],E[:,-1])-P**2*dots(X,X)
        ok=(margin>0)
        if not ok.any():continue
        gr=gr[ok]
        order=np.argsort(dots(gr[:,0],gr[:,0]))
        gr=gr[order]
        d=find(gr[:,0],gr[:,1:],h,k,step)
        if d:return d


def main():
    ap=ArgumentParser()
    ap.add_argument("input",type=Path,help="suggestions to read or create")
    ap.add_argument("--solve",action="store_true",help="create new numerical suggestions")
    a=ap.parse_args()
    n,k,h=3,Q(5,39),Q(3,2)
    left=Q(16,125)
    p=1-left*h
    gamma=p**n/(p**n+h*sum(p**i for i in range(n)))
    if a.solve:
        z=explore(n,h,Q(1,8),False,(3,1))
        t,s0,ok0=reduce(z,2)
        data=explore(n,h,k,False,(3,1))
        # Solve with the rate at the lower curvature endpoint and
        # slacks at the upper one. Warm-start from the nearby problem.
        data.update(gamma=str(gamma),rank2=t)
        y,s1,ok1=reduce(data,2)
        save=dict(seed=z,center=t,robust=y,base=data,success=[ok0,ok1],residuals=[s0,s1])
        a.input.write_text(json.dumps(save,indent=2)+"\n",encoding="utf-8")
    else:
        y=json.loads(a.input.read_bytes())["robust"]
    d=search(n,h,k,y,1,80,301)
    if not d:
        raise ArithmeticError("No integer data for this seed. Use the archived suggestions.")
    print("Integer recovery",d)
    eps=Q(1,2**18)
    for width in [0,eps]:
        record=audit(d["start"],d["gradients"],d["f"],(h-width,h+width),(left,k))
        assert record["switches_at_each_h"]
        print("Rigorous lower bound on the squared excess",record["squared_excess_at_least"])


if __name__=="__main__":
    main()
