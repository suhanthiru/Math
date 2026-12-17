"""One q-flat restriction via a quadratic pencil. Discovery experiments.

Compute the least (Fisher loss + odd test) for fixed beta and conditional
qubits over ALL tangents K, with positivity constraints dropped, and
ALL q-flat projective bases. The angular test may be mixed before solving.
"""
from flat_fisher import matrices, I, P, Te, cov, dot, adj, secular
from binary_odd import k, spectral
import numpy as np
from numpy.linalg import eigh
from scipy.optimize import minimize, minimize_scalar
from concurrent.futures import ProcessPoolExecutor
import json,argparse

def tm(t):
    if t<1.e-5:
        return 1+t/3+t*t/5+t**3/7,1/3+2*t/5+3*t*t/7+4*t**3/9
    h=np.sqrt(t)
    a=np.arctanh(h)/h
    return a,(1./(1-t)-a)/(2*t)

def quad(x):
    t,u=x*x
    a,b=tm(t);c,d=tm(u)
    w=tm(.5*(t+u))[1] if abs(t-u)<min(1-t,1-u)*2e-6 else (a-c)/(t-u)
    return np.array([[b,w],[w,d]])

def matrices1(B,x,z,model="log",real=True,weights=False):
    # K=(H-xmean beta)/delta, K_qq=A=p(1-p). Other coordinates are free.
    # A real beta can always be chosen by diagonalizing the lower block
    # and changing two phases. For real=True we also restrict K and F.
    a,U=eigh(B)
    if min(a)<=0:raise ValueError("nonpositive")
    L=spectral(a,None,model)
    avg=(a[:,None]+a)/2
    p=np.array([B[0,0].real,1.-B[0,0].real])
    A=p.prod()
    F,J=matrices(real)
    K=np.concatenate([np.diag([A,-A/2,-A/2])[None,:,:],F])
    X=adj(U)@K@U
    n=len(K)
    X=X.reshape(n,9)
    met=(X.conj()@(X/L.ravel()).T).real
    V=cov(B,F)
    d=x[0]-x[1]
    H=d*K
    H[0]+=p@x*B
    b=H*.5;c=-b
    b[0]+=B*.5;c[0]+=B*.5
    G=np.array([P,I-P])
    W=(b[None]@((((1.-x)*z)[:,None,None]*G)[:,None])-
       ((((1.+x)*z)[:,None,None]*G)[:,None])@c[None])/d
    W=adj(U)@W@U
    T=quad(x)
    def gram(X,Y):
        Q=Y.reshape(2,-1)
        return (X.reshape(2,n,9).conj().transpose(1,0,2).reshape(n,18)@
                ((T@Q).reshape(2,n,9)/avg.ravel()).transpose(1,0,2).reshape(n,18).T).real
    A=.5*(W+adj(W))
    S=.5j*(adj(W)-W)
    D=gram(A,S) if not real else np.zeros_like(met)
    return dict(met=met,V=V,J=J,op=(gram(A,A),gram(S,S),D+D.T),
                K=K,F=F,p=p,A=p.prod(),x=x,z=z,delta=d,B=B,weights=(W,avg) if weights else None)

def reduced(g,w=.5,sk=0.,detail=False):
    # Hermitian-test weight 1-w, anti-Hermitian weight w,
    # mixed coefficient sk subject to sk^2 <= w(1-w).
    A,S,D=g["op"]
    m=g["met"]+(1.-w)*A+w*S+sk*D
    a=np.linalg.inv(m[1:,1:])
    h=-a@m[1:,0]
    c=m[0,0]+h@m[1:,0]
    v=g["V"]-a
    y,t,f=secular(v+2.e-13*np.eye(len(v)),h,g["J"])
    cost=(c-y)/g["A"]
    if not detail:return cost
    x=g["x"];z=g["z"];p=g["p"];d=g["delta"];B=g["B"]
    k0=(k(p@x,abs(p@z))-p@k(x,abs(z)))/(d*d*g["A"])
    u=np.r_[1.,h+a@f]
    K=np.einsum('i,ijk->jk',u,g["K"])
    H=d*K+(p@x)*B
    F=np.einsum('i,ijk->jk',f,g["F"])
    rms=np.linalg.norm(F)/np.sqrt(3.)
    eig=np.linalg.eigvalsh(np.array([B+H,B-H]))
    return dict(value=cost,score=cost-k0,e=k0,ratio=cost/k0 if k0>1.e-7 else None,
                p=p.tolist(),x=x.tolist(),z=z.real.tolist(),im=z.imag.tolist(),B=B.tolist(),
                alpha=w,mix=sk,lag=t,slack=f@g["J"]@f,spec=eig.tolist(),
                loss=(u@g["met"]@u-2*(u[1:]@f)+f@g["V"]@f)/g["A"],
                herm=u@A@u/g["A"],skew=u@S@u/g["A"],mixed=u@D@u/g["A"],
                shape=np.linalg.eigvalsh(F/max(1e-20,rms)).tolist())

def best(g,mode,detail=False):
    if mode=='fast':
        w=max([0.,.2,.5,1.],key=lambda v:reduced(g,v))
        return reduced(g,w,0.,detail)
    if mode in ('max','half'):
        b=1 if mode=='max' else .5
        r=minimize_scalar(lambda v:-reduced(g,v),bounds=(0,b),method="bounded",
                          options=dict(xatol=1.e-4))
        w=max([0.,r.x,b],key=lambda v:reduced(g,v))
        return reduced(g,w,0.,detail)
    return reduced(g,float(mode),0.,detail)

def parameter(v):
    p,s,r,t=v[:4]
    b=1-p
    B=np.diag([p,b*s,b*(1-s)])
    B[0,1:]=B[1:,0]=np.sqrt(p*b)*r*np.array([np.sqrt(s)*np.cos(t),np.sqrt(1-s)*np.sin(t)])
    x=v[4:6]
    z=v[6:8]*np.sqrt(1.-x*x)
    if len(v)>8:
        z=z.astype(complex)
        z[0]*=np.exp(1j*v[8])
    return B,x,z

def one(job):
    i,model,kind,mode=job
    rng=np.random.default_rng(54690+i)
    t=2.e-4
    bounds=[(t,.90),(t,.5),(0.,1.-t),(0.,np.pi/2)]+[(-1.+t,1.-t)]*4
    if kind=="complex":bounds+=[(-1.6,1.6)]
    v=rng.uniform(*np.array(bounds).T)
    if i%3!=2:
        v[:4]=[rng.uniform(.005,.2),rng.uniform(.008,.18),rng.uniform(0,.9),rng.uniform(0,.3)]
    v[4:8]=[[.85,.7,.26,.36],[.982,.61,.30,.5],[.016,.998,.99,.02],[.91,.54,.05,.6],
              [.48,.52,.57,.48],[.64,.14,.06,.76],[.43,.51,.6,.47],[.05,.157,.14,.045]][i%8]
    if kind=="complex":v[8]*=.15
    rows=[]
    def fn(v,eps=0.,detail=False):
        B,x,z=parameter(v)
        if abs(x[0]-x[1])<.00025:return 30.
        p=np.array([v[0],1-v[0]])
        val=(k(p@x,abs(p@z))-p@k(x,abs(z)))/(x[0]-x[1])**2/p.prod()
        if not detail and val<=0. and eps>0:return 10.-val
        m=matrices1(B,x,z,model,kind=="real")
        J=best(m,mode,detail)
        if detail:return J
        if eps<0:return J+eps*val
        return (J+eps)/max(val,1e-7)
    try:
        for eps in [-2.,1.e-5,1.e-8]:
            res=minimize(fn,v,args=(eps,),bounds=bounds,method='L-BFGS-B',
                   options=dict(maxiter=65,ftol=2.e-9,gtol=2.e-7))
            v=res.x;row=fn(v,detail=True)
            if not isinstance(row,dict) or row["e"]<1.e-6:break
            rows.append(dict(i=i,model=model,kind=kind,mode=mode,eps=eps,v=v.tolist(),**row))
    except Exception as e:
        print(i,type(e).__name__,str(e),flush=True)
    return rows

def main():
    pa=argparse.ArgumentParser()
    pa.add_argument("--modes",nargs="+",default=["harm/real/fast","log/real/fast","harm/herm/fast"])
    pa.add_argument("--starts",type=int,default=16)
    pa.add_argument("--workers",type=int,default=4)
    pa.add_argument("--out",default="results/flat-odd.jsonl")
    a=pa.parse_args()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,"w") as f:
        for mode in a.modes:
            rows=[]
            jobs=[(i,*mode.split("/")) for i in range(a.starts)]
            for batch in pool.map(one,jobs):
                for row in batch:
                    print(json.dumps(row),file=f,flush=True);rows.append(row)
            if rows:
                r=min(rows,key=lambda y:y['ratio'])
                print(mode,len(rows),r["i"],r["ratio"],r["score"],np.round(r["v"],5),np.round(r["shape"],4),flush=True)
            else:print(mode,'no rows')
if __name__=="__main__":main()
