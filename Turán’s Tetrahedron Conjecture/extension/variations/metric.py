"""A fixed inverse Hessian metric from the numerical dual weighted flag products."""
from natural import *
from pathlib import Path
def calibration(C,y,tau=10000,cutoff=3.e-5,load=None):
    m=C.m
    K=C.K
    table={}
    total=0
    if load is None:
        for j,a in m.m.items():
            V=m.V[j]
            n=a.a.n
            B=(a.A.T@y).reshape(n,n)
            w=a.w[0]
            assert np.all(a.w==w)
            use=np.flatnonzero(np.max(abs(B),axis=0)>1.e-13)
            M=B[np.ix_(use,use)]
            if not len(M) or M.trace()<cutoff/(4*w):continue
            values,vec=linalg.eigh(M,subset_by_value=(cutoff/w,np.inf),overwrite_a=True,check_finite=False)
            if not len(values):continue
            r=len(values)
            total+=r
            U=np.zeros((n,r));U[use]=vec*np.sqrt(1-1/(1+2*tau*w*values))
            table[j]=U
            A=a.A
            ids=np.flatnonzero(np.diff(A.indptr))
            el,codes=np.unique(A.indices,return_inverse=True)
            Amini=sparse.csr_matrix((A.data,codes.astype('i4'),A.indptr),shape=(C.n,len(el)))[ids]
            vu=V[el%n]
            uu=U[el//n]*np.sqrt(4*w)
            chunk=max(1,int(9000000/(max(len(el),len(ids))*V.shape[1])))
            full=len(ids)>C.n*.7
            if full:Amini=A
            log('metric',j,'eigenvectors',r,'pairs',len(el),'hosts',len(ids),'batch',chunk)
            for u0 in range(0,r,chunk):
                arr=(uu[:,u0:u0+chunk,None]*vu[:,None,:]).reshape(len(el),-1)
                if full:
                    left=sparse.csr_matrix((A.data,codes.astype('i4'),A.indptr),shape=(C.n,len(el)))@arr
                    K-=left@left.T
                else:
                    left=Amini@arr
                    K[np.ix_(ids,ids)]-=left@left.T
                del arr,left
    else:
        with np.load(load+'.npz') as fields:
            table={int(k):fields[k] for k in fields}
        C.K[:]=np.load(load+'.npy',mmap_mode='r')
    log('metric rows',total,'trace',K.trace(),'minimum diagonal',min(K.diagonal()))
    basic=m.move
    def apply(x):
        J,v=basic(x)
        for j,u in table.items():J[j]-=u@(u.T@J[j])
        return J,v
    m.move=apply
    u=np.random.default_rng(49).normal(size=C.n)
    pr,_=m.predict(m.move(u))
    log('kernel residual',abs(K@u-pr).max())
    assert max(abs(K@u-pr))<1.e-9
    return table
def solve(C,prefix,eta,extra=None,initial=None,limit=8):
    m=C.m;P=C.active
    if initial is not None:P.active=initial>1.e-11
    b=C.b
    if extra is not None:b=b+m.predict(extra)[0]
    qprev=0 if extra is None else energy(m,extra)
    log('solving',prefix,eta)
    for step in range(limit):
        alpha,obj,cost=P.solve(b+qprev,eta,verbose=(step==0))
        adjust=m.move(-alpha)
        move=adjust if extra is None else add(adjust,extra)
        q=energy(m,move)
        y=alpha/eta
        pred=(b-C.K@alpha+q)/C.d
        residual=max(abs(q-qprev))
        log(step,'use',sum(P.active),cost,'max/mean µ',round(max(pred)*1e6,9),round((C.d*y)@pred*1e6,9),'norm',round(beta_norm(move),5),'res',round(residual*1e6,10))
        if residual<5.e-12:break
        if not beta_norm(move)<1.5 or step>=2 and max(pred)>1.e-5:return
        qprev=q
    return move,y,pred
def driver(name,tau,cutoff,steps):
    z=State()
    C=Cached(z,[.1,1.,1.,.6],total=8500)
    old=np.load('move300.npz');n=len(old['h'])
    assert np.array_equal(old['h'],C.m.h[:n])
    y=np.r_[old['alpha'],np.zeros(C.n-n)]
    C.active.active=y>1.e-11
    base=name+'-kernel'
    if Path(base+'.npy').is_file():
        calibration(C,y,load=base)
    else:
        table=calibration(C,y,tau,cutoff)
        np.savez(base+'.npz',**{str(j):v for j,v in table.items()})
        np.save(base+'.npy',C.K)
    for eta in steps:
        r=solve(C,name,eta)
        check(C,name+str(eta),r)
if __name__=='__main__':driver(sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),list(map(int,sys.argv[4:])))
