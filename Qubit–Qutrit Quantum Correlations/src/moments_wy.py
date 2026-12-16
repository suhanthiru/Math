"""Moment relaxation combined with sharp same-label contraction.
The last two variables are coordinates of the tangent in the
whitened plane with Gram M.
"""
from reduced_moments import *
def total(y,mode,detail=False):
    q=data(y)
    p=q['p'];x=q['x'];z=q['z']
    L=q['L'];Z=q['Z'];W=q['W'];C=q['C']
    M=np.array([[L,Z],[Z,W]])
    V=L+W+2*Z+C*C
    g=np.linalg.cholesky(M+np.eye(2)*1.e-16)@y[10:12]
    v=np.r_[1.,g]
    met,H,S=bound(**q,mode='full')
    ell=v@met@v
    r=(C+g.sum())/np.sqrt(V)
    wy=.5*max(0.,np.sqrt(3.)-abs(r))**2
    h=v@H@v;s=v@S@v
    odd=max(h,s) if mode=='max' else max(h,.5*(h+s))
    # smooth max
    D=lambda a,b:0.5*(a+b+np.hypot(a-b,1.e-6))
    if not detail:odd=D(h,s) if mode=='max' else D(h,.5*(h+s))
    cost=(max(ell,wy) if detail else D(ell,wy))+odd
    den=(x[0]-x[1])**2*p*(1-p)
    b=np.array([p,1.-p])
    e=(k(b@x,b@z)-b@k(x,z))/den if abs(x[0]-x[1])>1.e-3 else -1.
    if not detail:return cost,e
    q.update(x=x.tolist(),z=z.tolist())
    return dict(score=cost-e,cost=cost,e=e,**q,ell=ell,r=r,wy=wy,g=g.tolist(),
                H=h,S=s,ratio=cost/e if e>1.e-7 else None)
def one(job):
    i,mode=job
    rng=np.random.default_rng(i+54333)
    a=1.e-4
    bounds=[(a,.98),(-.999,.999),(-1.+a,1.-a),(a,1.-a)]+[(-1.+a,1.-a)]*6
    y=np.r_[rng.uniform(*np.array(bounds).T),rng.uniform(-1.,1.,2)]
    bounds+=[(-7.,7.)]*2
    if i%3==1:y[0]=.05;y[1]=0.;y[3]=.07
    if i%3==2:y[:6]=[.09,0.,.93,.001,-.999,.999]
    if i%4==1:y[6:10]=[.9824,.6095,.3079,.4982]
    if i%4==0:y[6:10]=[.005,.987,.95,.001]
    if i%4==2:y[6:10]=[.95,.6,.01,.05]
    if i%4==3:y[6:10]=[.8,.2,.15,.9]
    rows=[]
    for e in [3.,1.e-5,1.]:
        def fn(v):
            c,f=total(v,mode)
            return c-e*f if e>=1 else (c+2*e)/max(f,1.e-5)
        o=minimize(fn,y,bounds=bounds,method='L-BFGS-B',options=dict(maxiter=170,ftol=2.e-10))
        y=o.x
        row=total(y,mode,True)
        if row['e']<1.e-7:break
        rows.append(dict(i=i,eps=e,v=y.tolist(),mode=mode,**row))
    return rows
if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--workers',type=int,default=4)
    pa.add_argument('--starts',type=int,default=24)
    pa.add_argument('--modes',nargs='+',default=['max','half'])
    pa.add_argument('--out',default='results/moments-wy.jsonl')
    a=pa.parse_args()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for mode in a.modes:
            rows=[]
            for line in pool.map(one,[(i,mode) for i in range(a.starts)]):
                for r in line:
                    print(json.dumps(r),file=f,flush=True);rows.append(r)
            print(mode,len(rows),min(row['score'] for row in rows),flush=True)
            print(min(rows,key=lambda r:r['ratio']),flush=True)
