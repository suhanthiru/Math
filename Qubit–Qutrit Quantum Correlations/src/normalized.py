"""Reproducible Gibbs search minimizing G/(x^2 V_Z + z^2 V_X).

All logs natural. Screening only. The disproof test is G<0 on the
separately verified, exact decimal Gram factor; never infer its sign from
the numerical optimizer. One JSON record per globally indexed start.
"""
from __future__ import annotations
import argparse, hashlib, json, os, time
from functools import lru_cache
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from cqc import X,Y,Z,I2,proj,unit,ket,fourier,basis,info,save_matrix

VERSION = "N1"
BASE_SEED=1366307
maxcoef = 12.
def adj(x): return x.conj().T
def dlog(x):return np.log(np.maximum(x,1e-300))

@lru_cache(None)
def design(n):
    """Independent traceless generators in A,B,Z-Q and X-R sectors."""
    d=[]
    for j in range(1,n):
        t=np.arange(n)
        d.append(np.diag(((t<j)-j*(t==j))*np.sqrt(2/(j*(j+1)))))
    b=d.copy()
    for i in range(n):
        for j in range(i):
            t=np.outer(ket(n,i),ket(n,j))
            b.extend([t+t.T,1j*(t-t.T)])
    U=fourier(n)
    return np.array([np.kron(g,np.eye(n))for g in [X,Y,Z]]
        +[np.kron(I2,g)for g in b]+[np.kron(Z,g)for g in d]
        +[np.kron(X,U@g@adj(U))for g in d])

def project(H,n):
    A=design(n)
    return np.einsum('ijk,kj->i',A,H).real/np.sum(abs(A)**2,axis=(1,2))

def rel(a,b):
    """a log(a/b) - a + b. Positive arrays with broadcasting."""
    y=a/b
    t=y-1.
    ix=abs(t)<.005
    u=t[ix]
    v=a*(dlog(a)-dlog(b))+(b-a)
    v[ix]=np.broadcast_to(b,t.shape)[ix]*u*u*(.5+u*(-1/6+u*(1/12+u*(-1/20+u*(1/30+u*(-1/42+u/56))))))
    return v

def cost(t,n,targets,detail=False):
    # The product reference and measured tables are not held fixed.
    P=design(n)
    H=np.einsum('i,ijk->jk',t,P)
    w,U=np.linalg.eigh(H)
    e=np.exp(w-w[-1]);e/=e.sum()
    W=U*np.sqrt(e)
    r=W@adj(W)
    h=r.reshape(2,n,2,n)
    a,b=h.trace(axis1=1,axis2=3),h.trace(axis1=0,axis2=2)
    sa,ua=np.linalg.eigh(a)
    sb,ub=np.linalg.eigh(b)
    sa=np.maximum(sa,1.e-30);sb=np.maximum(sb,1.e-30)
    loga=(ua*dlog(sa))@adj(ua);logb=(ub*dlog(sb))@adj(ub)
    ref=np.kron(sa,sb)
    ov=abs(adj(U)@np.kron(ua,ub))**2
    I=np.sum(ov*rel(e[:,None],ref[None,:]))
    G=H-np.kron(loga,np.eye(n))-np.kron(I2,logb)
    g=I
    meat=[]
    for O in [np.eye(2*n),basis(2,n)]:
        p=np.sum(abs(adj(O)@W)**2,axis=1).reshape(2,n)
        cols=p.sum(0)
        m=p.sum(1,keepdims=True)*cols[None,:]
        j=rel(p,m).sum()
        J=(O*(dlog(p)-dlog(m)).ravel())@adj(O)
        G-=J; g-=j
        y=(p[0]-p[1])/cols
        mean=p[0].sum()-p[1].sum()
        dev=y-mean
        v=cols@(dev**2)
        dv=dev**2+2*dev*(np.array([[1.],[-1.]])-y[None,:])
        V=(O*dv.ravel())@adj(O)
        meat.append((v,V,mean,j,J,cols,y))
    (vq,dq,z,iq,IQ,bq,zq),(vr,dr,x,ir,IR,br,xr)=meat
    N=x*x*vq+z*z*vr
    X0=np.kron(X,np.eye(n));Z0=np.kron(Z,np.eye(n))
    D=x*x*dq+z*z*dr+2*x*vq*X0+2*z*vr*Z0
    # Differentiation is on the trace-one manifold. Scalar terms drop out.
    floor,bb,vmin=targets
    den=N+max(floor*1.e-6,1.e-14)
    val=g/den
    G=(G-val*D)/den
    for signal,gt,test,k in [(x,X0,bb,2.),(z,Z0,bb,2.),(N,D,floor,6.),
                               (vq,dq,vmin,2.),(vr,dr,vmin,2.)]:
        if abs(signal)<test:
            dev=abs(signal)/test-1
            val+=k*dev**2
            G+=2*k/test*dev*(1 if signal>=0 else -1)*gt
    if detail:
        return dict(score=float(val),gap=float(g),ratio=float(g/N) if N>0 else None,
              N=float(N),x=float(x),z=float(z),y=float(np.trace(a@Y).real),
              I=float(I),iq=float(iq),ir=float(ir),vq=float(vq),vr=float(vr),
              qprob=bq.tolist(),rprob=br.tolist(),zq=zq.tolist(),xr=xr.tolist(),
              beta=sb.tolist(),spec=e.tolist(),t=t.tolist(),factor=save_matrix(W))
    distance=w[:,None]-w
    at=abs(distance)>1.e-5
    L=np.divide(e[:,None]-e,distance,out=(e[:,None]+e)*.5,where=at)
    M=adj(U)@G@U
    M-=np.eye(2*n)*np.dot(M.diagonal(),e)
    B=U@(M*L)@adj(U)
    return float(val),np.einsum('ijk,kj->i',P,B).real

def seed(i):
    rng=np.random.default_rng(BASE_SEED+i)
    # Label ordering is arbitrary. Distinguished rays are always 0 and F_3[:,0].
    n=3
    d=design(n)
    idn=np.eye(3)
    a=ket(n,0);b=fourier(n)[:,0]
    q,r=proj(a),proj(b);w=proj(unit([0.,1.,-1.]))
    kind=i%6
    t=rng.normal(size=15)*rng.uniform(.04,1.1)
    t[:3]*=[.47,.12,.47]
    if kind in (1,2,3):
        # Extreme qubit curvatures, proximity to a plane, or an outside flag.
        l=rng.uniform(.06,.52)
        h=rng.uniform(.035,.6)
        s=rng.choice([-1.,1.])
        H=np.kron(l*(Z+X),idn)+h*(np.kron(Z,q-.5*idn)+s*np.kron(X,r-.5*idn))
        if kind!=1:H+=np.kron(I2,w*((-1 if kind==2 else 1)*rng.uniform(1.,10.)))
        t=project(H,3)+t*10**rng.uniform(-3.,-.35)
    if kind==4:
        # Biases near the endpoint of the qubit variance comparison.
        t[:3]=[.77,.0,.54]
        t[3:11]*=1.1
        t[11:]*=.25
    if kind==5:
        # Start with a sharp, nearly classical correlation in a random basis.
        if rng.integers(2):
            H=np.kron(X,r-.33*idn)*rng.uniform(.18,2.5)+np.kron(I2,r)*rng.uniform(-2,2)
        else:
            H=np.kron(Z,q-.33*idn)*rng.uniform(.18,2.5)+np.kron(I2,q)*rng.uniform(-2,2)
        t=project(H,3)+t*.17
    base=[(3.e-6,.06,1.e-5),(2.e-4,.15,.0007),(.003,.25,.008),
          (.015,.32,.016),(.00002,.035,.00002),(.001,.40,.0003)]
    return np.clip(t,-maxcoef,maxcoef),base[(i//6)%len(base)]

def solve(i,steps):
    start,targets=seed(i)
    ans=minimize(cost,start,args=(3,targets),method="L-BFGS-B",jac=True,
       bounds=[(-maxcoef,maxcoef)]*15,options=dict(maxiter=steps,maxcor=28,
        maxls=60,ftol=2.e-14,gtol=2.e-10))
    row=cost(ans.x,3,targets,True)
    check=info_from_factor(row)
    if abs(check["gap"]-row["gap"])>1e-11:
        raise ArithmeticError("gap mismatch")
    return dict(id=i,seed=BASE_SEED+i,kind=i%6,targets=targets,steps=steps,
        success=bool(ans.success),message=str(ans.message),nit=int(ans.nit),calls=int(ans.nfev),
        direct=check["gap"],**row)

def info_from_factor(row):
    f=row["factor"]
    W=np.array(f['re'])+1j*np.array(f['im'])
    r=W@adj(W);r/=r.trace().real
    return info(r)

def control():
    from controls import published24, published33
    from interval_gram import evaluate,ctx
    print("basis control (2 x 4)",info(published24()))
    print("basis control (3 x 3)",info(published33(),3))
    assert -.015028<info(published24())["gap"]<-.015027
    assert -.013926<info(published33(),3)["gap"]<-.013925
    rng=np.random.default_rng(638123)
    errors=[]
    for n in [2,3,4]:
        d=len(design(n))
        for k in range(4):
            x=rng.normal(size=d)*.3
            y=unit(rng.normal(size=d))
            targets=(.0005,.08,.002)
            f,g=cost(x,n,targets)
            h=1e-5
            grad=(cost(x+h*y,n,targets)[0]-cost(x-h*y,n,targets)[0])/(2*h)
            err=abs(g@y-grad)/(1+abs(grad))
            errors.append(err)
            row=cost(x,n,targets,True)
            assert abs(info_from_factor(row)['gap']-row['gap'])<5.e-13
            if n==3:
                for bits in [192,320]:
                    ctx.prec=bits
                    check=evaluate(json.loads(json.dumps(row['factor']),parse_float=str))
                    assert abs(check[-1]-float(row['gap']))<1.e-12
    assert max(errors)<2.e-6, errors
    print("12 gradient checks, maximum scaled error",max(errors))
    # The same optimizer must lower the gap below zero in dimension four.
    p=published24()
    s,V=np.linalg.eigh(p)
    t=project((V*np.log(1.e-7+s.clip(0)))@adj(V),4)
    nofloor=(1.e-6,.1,.01)
    ans=minimize(cost,t,args=(4,nofloor),jac=True,method='L-BFGS-B',
                 bounds=[(-maxcoef,maxcoef)]*len(t),options=dict(maxiter=120))
    row=cost(ans.x,4,nofloor,True)
    print("4-level optimized",row["gap"],row["ratio"],row["N"])
    assert row["gap"]<-1.e-5 and abs(row["gap"]-info_from_factor(row)["gap"])<5.e-13
    print("CONTROLS OK")

def digest():
    h=hashlib.sha256()
    for f in (Path(__file__),Path(__file__).with_name("cqc.py")):
        h.update(f.read_bytes().replace(b"\r\n",b"\n"))
    return h.hexdigest()

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument("--control",action="store_true")
    pa.add_argument("--out",type=Path,default=Path("results/normalized"))
    pa.add_argument("--steps",type=int,default=480)
    pa.add_argument("--shards",type=int,default=1)
    pa.add_argument("--shard",type=int,default=0)
    pa.add_argument("--total",type=int,default=216)
    opt=pa.parse_args()
    if opt.control:return control()
    if not 0<=opt.shard<opt.shards or min(opt.total,opt.steps)<=0:
        raise SystemExit("bad shard, total or step limit")
    opt.out.mkdir(exist_ok=True,parents=True)
    tag=digest()
    t0=time.monotonic()
    print(VERSION,tag,vars(opt),flush=True)
    import scipy,sys
    for i in range(opt.shard,opt.total,opt.shards):
        path=opt.out/f"{i:07d}.json"
        if path.exists():
            r=json.loads(path.read_text())
            if (r['version'],r['digest'],r['steps'],r['id'])!=(VERSION,tag,opt.steps,i):
                raise ValueError("existing record has a different specification "+str(path))
            continue
        row=solve(i,opt.steps)
        row.update(version=VERSION,digest=tag,python=sys.version.split()[0],
                   scipy=scipy.__version__,numpy=np.__version__)
        data=json.dumps(row,allow_nan=False,sort_keys=True)
        tmp=path.with_suffix(f".{os.getpid()}.part")
        tmp.write_text(data+"\n",encoding="ascii")
        if path.exists(): raise RuntimeError("overlapping shards")
        tmp.replace(path)
        print(i,row["success"],row["nit"],row["gap"],row["ratio"],row["N"],
              round(time.monotonic()-t0,2),flush=True)

if __name__=="__main__":main()
