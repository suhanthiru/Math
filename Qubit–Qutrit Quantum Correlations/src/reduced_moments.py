"""Five real moments for a qutrit score and a single flat vector.
Exploratory minimization of crossed lower bounds. Negative auxiliary
values only disprove these lower bounds as a route to the theorem.
"""
import numpy as np
from binary_odd import u,wt,k
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import minimize
import argparse,json
def data(v):
    # last four variables define x,z
    p=v[0]
    b=1-p;A=p*b
    X=v[1]
    t=v[2]
    B=np.sqrt(1.-t*t)
    r=v[3]
    d=v[4]
    Z0=v[5]
    w=1-X*X
    s=r*b*w
    h=d*np.sqrt(w*(1.-r))
    off=b*X*h+b*w*np.sqrt(r*(1.-r)*(1.-d*d))*Z0
    s0=s+b*X*X
    Y=np.sqrt(p/(2*b))*((2*s0-b)*t+2.*B*off)
    n=np.sqrt(.5*A)*(X*t+h*B)
    Z=n-X*Y
    L=s+p*w
    W=b*.5-Y*Y/p
    C=(1.-2*p)*X-Y
    x=v[6:8]
    z=v[8:10]*np.sqrt(1.-x*x)
    return dict(p=p,X=X,t=t,s=s,C=C,Y=Y,Z=Z,L=L,W=W,x=x,z=z)
def bound(p,X,s,C,Y,Z,L,W,x,z,mode,detail=False,t=None):
    # Gram of the centered P, U, T after projecting out P,Pi
    a,b,c=1.,1.,1.
    l0=X*X+L
    M=np.array([[L,Z],[Z,W]])+1.e-18*np.eye(2)
    det=L*W-Z**2
    Mi=np.array([[W,-Z],[-Z,L]])/max(det,1.e-28)
    V=C*C+L+W+2*Z
    d=np.array([s-p*(1.-X*X),-Z])
    q=Mi@d
    j=np.array([X,q[0],q[1]])
    h=np.array([C,1.,1.])
    ld=3.*l0-X**2-d@q
    D=np.eye(3);D[1:,1:]=Mi
    met=D-np.outer(h,h)/max(V,1.e-22)+np.outer(j,j)/max(ld,1.e-22)
    xx=x[0]-x[1]
    if abs(xx)<1.e-8: xx=1.e-8
    r=z/(1.-np.outer(u*u,x*x))
    T=r.T@(wt[:,None]*r)
    U=np.array([[-X*.5,.5,0.],[X*.5,.5,0.]])
    K=np.array([[0.,0.,0.],[0.,0.,1.]])
    H=U.T@T@(Mi[0,0]*U+Mi[0,1]*K)+K.T@T@(Mi[1,0]*U+Mi[1,1]*K)
    x0=x.mean()
    D=np.array([[X*(1-x0*x[0])/xx,-.5*x[0],0.],[-X*(1.-x0*x[1])/xx,.5*x[1],0.]])
    S=D.T@T@D/l0
    if mode=='full':return met,H,S
    p0=np.array([p,1.-p])
    e=(k(x@p0,z@p0)-p0@k(x,z))/(xx*xx*p*(1.-p)) if abs(xx)>5.e-4 else -1.
    def opt(a):
        m=met+H+a*(S-H)
        r,s,t=m[1,1],m[1,2],m[2,2]
        g=(m[0,2]*s-m[0,1]*t)/max(r*t-s*s,1.e-26)
        h=(m[0,1]*s-m[0,2]*r)/max(r*t-s*s,1.e-26)
        v=np.array([1.,g,h])
        return m[0]@v,v
    if mode=='half' or mode=='max':
        y=0.
        val,v=opt(y)
        if v@(S-H)@v>0.:
            y=1. if mode=='max' else .5
            val,v=opt(y)
            if v@(S-H)@v<0.:
                a=0.;b=y
                for _ in range(12):
                    y=(a+b)*.5
                    val,v=opt(y)
                    if v@(S-H)@v<0:b=y
                    else:a=y
    else:
        y=float(mode);val,v=opt(y)
    if detail:
        return dict(cost=val,e=e,ell=v@met@v,H=v@H@v,S=v@S@v,g=v[1:].tolist(),weight=y,
                    ratio=val/e if e>1.e-7 else None,score=val-e)
    return val,e
def main1(args):
    i,mode=args
    rng=np.random.default_rng(i+54333)
    a=1.e-4
    bounds=[(a,.98),(-.999,.999),(-1.+a,1.-a),(a,1.-a)]+[(-1.+a,1.-a)]*6
    y=rng.uniform(*np.array(bounds).T)
    if i%3==1:y[0]=.05;y[1]=0.;y[3]=.07
    y[6:]=[.9824,.6095,.3079,.4982] if i%4==1 else rng.uniform(.1,.95,4)
    if i%4==0:y[6:]=[.005,.987,.95,.001]
    if i%4==2:y[6:]=[.95,.6,.01,.05]
    if i%4==3:y[6:]=[.8,.2,.15,.9]
    records=[]
    for e in [2.,1.e-4,1.e-7,1.]:
        def fn(v):
            c,f=bound(**data(v),mode=mode)
            return c-e*f if e>=1 else (c+2*e)/max(f,1.e-5)
        res=minimize(fn,y,bounds=bounds,method='L-BFGS-B',options=dict(maxiter=150,ftol=1.e-10))
        y=res.x;g=data(y)
        row=bound(**g,mode=mode,detail=True)
        if e==2 and row['e']<1.e-6:break
        g['x']=g['x'].tolist();g['z']=g['z'].tolist()
        records.append(dict(mode=mode,i=i,eps=e,v=y.tolist(),**g,**row))
    return records
if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--workers',type=int,default=4)
    pa.add_argument('--starts',type=int,default=30)
    pa.add_argument('--modes',nargs='+',default=['max','half','0.3'])
    pa.add_argument('--out',default='results/reduced-moments.jsonl')
    a=pa.parse_args()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for mode in a.modes:
            rows=[]
            for line in pool.map(main1,[(i,mode) for i in range(a.starts)]):
                for r in line:
                    print(json.dumps(r),file=f,flush=True);rows.append(r)
            print(mode,len(rows),min(row['score'] for row in rows),flush=True)
            for row in sorted([r for r in rows if r['ratio'] is not None],key=lambda r:r['ratio'])[:2]:
                print({i:np.round(v,7) for i,v in row.items() if i not in ('mode','v','i','eps')},flush=True)
