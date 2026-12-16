"""Additional necessary cut from the opposite orientation.
Upper bound the qutrit skew information of the singleton as a
fraction of its variance. Scale the real off-diagonal block so
that the SLD lower estimate or the exact BKM test is met.
"""
from reduced_moments import *
from binary_odd import mean
c=.215
radius=c/((np.sqrt(3.)-np.sqrt(2*c))**2+c)
def redo(v,mode):
    p=v[0];b=1.-p; A=p*b
    s0=b*v[3];off=b*np.sqrt(v[3]*(1.-v[3]))*v[4]
    sig=np.array([[s0,off],[off,b-s0]])
    # hraw / sqrt(A), coordinates along u and the orthogonal vector
    d=np.array([np.cos(v[1]),np.sin(v[1])])
    d2=v[5]
    norm=(d[0]**2*(b-s0)+d[1]**2*s0-2.*d[0]*d[1]*off)
    upper=np.sqrt((s0*(b-s0)-off**2)/(b*norm))
    z=(p+s0)*(p+b-s0)-off**2
    limit=np.sqrt(3.*radius*z/(norm+p))
    B=np.sqrt(1.-v[2]*v[2])
    m=min(limit,upper)
    if mode=='bkm':
        def f(t):
            d0,d1=np.sqrt(A)*t*d
            beta=np.array([[p,d0,d1],[d0,s0,off],[d1,off,b-s0]])
            a,U=np.linalg.eigh(beta)
            g=U[0]**2
            return (p-g@mean(a.clip(1.e-15),a.clip(1.e-15))@g)/A
        if f(m)>radius:
            a=0.;b0=m
            for _ in range(16):
                t=.5*(a+b0)
                if f(t)>radius:b0=t
                else:a=t
            m=a
    X,h=m*d*d2
    s=s0-b*X*X
    Y=np.sqrt(p/(2*b))*((2*s0-b)*v[2]+2.*B*off)
    n=np.sqrt(.5*A)*(X*v[2]+h*B)
    Z=n-X*Y
    L=s+p*(1-X*X)
    W=b*.5-Y*Y/p
    C=(1.-2*p)*X-Y
    x=v[6:8]
    z=v[8:10]*np.sqrt(1.-x*x)
    return dict(p=p,X=X,t=v[2],s=s,C=C,Y=Y,Z=Z,L=L,W=W,x=x,z=z)
def cutjob(job):
    i,mode,method=job
    rng=np.random.default_rng(i+2591)
    a=5.e-5
    bounds=[(a,.68),(-2*np.pi,2*np.pi),(-1.+a,1.-a),(a,1.-a)]+[(-1.+a,1.-a)]*6
    y=rng.uniform(*np.array(bounds).T)
    if i%3==1:y[0]=.04;y[1]=0.;y[3]=.04
    if i%3==2:y[:6]=[.10,-1.5,.9,.001,-.999,.999]
    if i%5==0:y[6:]=[.038,.997,.999,.005]
    if i%5==1:y[6:]=[.9824,.6095,.3079,.4982]
    if i%5==2:y[6:]=[.95,.6,.01,.05]
    if i%5==3:y[6:]=[.8,.2,.15,.9]
    if i%5==4:y[6:]=[.86,.7,.25,.35]
    rows=[]
    for e in [2.,2.e-5,1.e-7,1.]:
        def fn(v):
            c,f=bound(**redo(v,method),mode=mode)
            return c-e*f if e>=1 else (c+2*e)/max(f,1.e-5)
        o=minimize(fn,y,bounds=bounds,method='L-BFGS-B',options=dict(maxiter=120,ftol=1.e-10))
        y=o.x
        g=redo(y,method)
        row=bound(**g,mode=mode,detail=True)
        if row['e']<1.e-7:break
        g.update(x=g['x'].tolist(),z=g['z'].tolist())
        rows.append(dict(i=i,eps=e,v=y.tolist(),mode=mode,method=method,**g,**row))
    return rows
if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--workers',type=int,default=4)
    pa.add_argument('--starts',type=int,default=18)
    pa.add_argument('--modes',nargs='+',default=['max','half'])
    pa.add_argument('--method',default='sld')
    pa.add_argument('--out',default='results/moments-cut.jsonl')
    a=pa.parse_args()
    print('radius',radius)
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for mode in a.modes:
            rows=[]
            for line in pool.map(cutjob,[(i,mode,a.method) for i in range(a.starts)]):
                for r in line:
                    print(json.dumps(r),file=f,flush=True);rows.append(r)
            print(mode,len(rows),min(row['score'] for row in rows),flush=True)
            print(min(rows,key=lambda r:r['ratio']),flush=True)
