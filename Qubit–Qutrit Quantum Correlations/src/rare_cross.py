"""Limits of the two oriented pinching proofs for a common rare ray."""
from rare import settings,primal
from cqc import *
from flow import entropy_slope
import argparse,json
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor
def D(x,y,a):
    m,n=reduce(x)
    sx,gx,_=entropy_slope(x,x)
    sn,gn,_=entropy_slope(n,n)
    _,ga,h=entropy_slope(a,m)
    v=sx-sn-np.vdot(m,ga).real
    return v,gx-np.kron(I2,gn)-np.kron(ga,I2),-h
def objective(x,a,c):
    q,r=[proj(e) for P,e in settings(c)]
    def ref(A):return np.eye(4)-2*A
    val,g,h,_=primal(x,a,c)
    v,w,z=D(x,None,a)
    H=val+v;G=g+w;K=h+z
    records=[]
    def comm(u,D):
        return (D+u@D@u)/2
    for P,J in [(X,q),(Z,r)]:
        U=np.kron(P,I2);V=ref(np.kron(I2,J))
        d,b,e=H,G.copy(),K.copy()
        for O,t,control in [(V,1,False),(U,1,True),(U@V,-1,True)]:
            if t==1:A=lambda y:comm(O,y)
            else:A=lambda y:comm(V,comm(U,y))
            M=lambda y:comm(P,y) if control else y
            y=A(x)
            c0,B,L=D(y,None,M(a))
            d-=t*c0;b-=t*A(B);e-=t*M(L)
        records.append((d,b,e))
    return records

def grad(v,c,mode,temp):
    W=unpack(v[:-8],4);R=unpack(v[-8:],2)
    r=objective(gram(W),gram(R),c)
    scores=np.array([d[0] for d in r])
    if mode=='one':p=[1.,0.]
    elif mode=='average':p=[.5,.5]
    else:
        z=np.exp(-temp*(scores-scores.min()))
        p=z/z.sum()
    def conv(w,G):
        u=np.vdot(w,w).real
        g=G@w
        return -2/u*pack(g-w*np.vdot(w,g).real/u)
    d=p@scores if mode!='both' else scores.min()-np.log(z.sum())/temp
    return -d,np.r_[conv(W,p[0]*r[0][1]+p[1]*r[1][1]),conv(R,p[0]*r[0][2]+p[1]*r[1][2])]
def worker(job):
    mode,c,seed=job
    rng=np.random.default_rng(seed)
    v=np.r_[pack(unit(random_vec(rng,(4,4)))),pack(unit(random_vec(rng,(2,2))))]
    for temp in ([1.e4,1.e6] if mode=='both' else [1.e4]):
        o=minimize(grad,v,args=(c,mode,temp),jac=True,method='L-BFGS-B',options=dict(maxiter=350,gtol=1.e-9,ftol=1.e-15))
        v=o.x
    y=gram(unpack(v[:-8],4));a=gram(unpack(v[-8:],2))
    A,B=objective(y,a,c)
    return dict(seed=seed,mode=mode,c=c,score=float(-o.fun),cross1=A[0],cross2=B[0],excess=primal(y,a,c)[0],
          alpha=save_matrix(a),rho=save_matrix(y))
if __name__=='__main__':
    with ProcessPoolExecutor(4) as e,open('results/rare-cross.jsonl','w') as f:
        for c in [1/3,.45]:
            for mode in ['one','average','both']:
                jobs=[(mode,c,421015+i) for i in range(24)]
                res=list(e.map(worker,jobs))
                for d in res:print(json.dumps(d),file=f,flush=True)
                y=max(res,key=lambda r:r['score'])
                print({k:v for k,v in y.items() if k not in ('alpha','rho')},flush=True)
