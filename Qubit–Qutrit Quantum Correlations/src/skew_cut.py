"""Explore conditional upper bounds on the normalized skew information
of an observable whose Fisher test fails. Test only of this implication,
no candidate bipartite states are produced.
"""
from beta_law import *
def measure(v,mode,w,choice,detail=False):
    if v.shape==(9,):W=v.reshape(3,3)
    else:W=unpack(v,3)
    B=W@W.conj().T
    B=B/B.trace().real
    u,U=np.linalg.eigh(B)
    u=u.clip(1.e-14)
    m=(u[:,None]+u)/2
    j=(u[:,None]-u)/(2*m)
    r=1.-np.sqrt(u[:,None]*u)/m
    if mode=='sld':k=(j*j/3.)*m
    elif mode=='wy':k=2*r*m/3.
    elif mode=='bkm':k=m-1./logmean_inverse(u,u[:,None])
    elif mode=='mix':k=(r*.6+j*j/30.)*m
    else:raise KeyError(mode)
    D=U.conj().T@ops@U
    D-=(np.einsum('aii,i->a',D,u).real)[:,None,None]*np.eye(3)
    xy=np.einsum('aij,bji->abij',D,D).real
    V=np.sum(xy*m,axis=(2,3))
    L=np.sum(xy*k,axis=(2,3))
    H=V[2:,:2]-L[2:,:2]
    C=H.T@np.linalg.solve(L[2:,2:]+V[2:,2:]*(157./43.)+np.eye(2)*1.e-14,H)
    W1=np.sum(xy[:2,:2]*m*j*j,axis=(2,3))
    A=(C-L[:2,:2])+w*W1
    if choice=='all':
        val,F=eigh(A,V[:2,:2]+1.e-13*np.eye(2))
        f=F[:,1];c=val[1]
    else:
        f=b0[:,0];f=f/np.sqrt(f@V[:2,:2]@f);c=f@A@f
    if detail:
        return dict(obj=c,contrast=f@C@f,loss=f@L[:2,:2]@f,skew=f@W1@f,
                B=save_matrix(B),Y=(f@b0).tolist(),p=np.real(np.diag(B)).tolist(),
                q=np.real(np.diag(fourier(3).conj().T@B@fourier(3))).tolist(),spec=u.tolist())
    return -c
def skewrun(job):
    mode,w,i,choice=job
    rng=np.random.default_rng(83195+i)
    x=rng.normal(size=9 if i%3 else 18)
    if i%3==2:x[5]-=4.;x[8]+=4.
    f=lambda y:measure(y,mode,w,choice)
    o=minimize(f,x,method='L-BFGS-B',options=dict(maxiter=120,ftol=1.e-11))
    d=measure(o.x,mode,w,choice,True)
    return dict(k=i,w=w,mode=mode,choice=choice,**d)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=12)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--modes',nargs='+',default=['sld','wy','bkm'])
    p.add_argument('--weights',nargs='+',type=float,default=[.08,.16,.22,.28])
    p.add_argument('--choices',nargs='+',default=['all','single'])
    p.add_argument('--out',default='results/skew-cut.jsonl')
    a=p.parse_args()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for mode in a.modes:
            for c in a.choices:
                for w in a.weights:
                    rows=list(pool.map(skewrun,[(mode,w,i,c) for i in range(a.starts)]))
                    for row in rows:print(json.dumps(row),file=f)
                    f.flush()
                    j=max(rows,key=lambda r:r['obj'])
                    print(mode,c,w,*[round(x,6) for x in (j['obj']/w,j['skew'],j['contrast']-j['loss'])],
                          np.round(j['p'],4),np.round(j['q'],4),flush=True)
