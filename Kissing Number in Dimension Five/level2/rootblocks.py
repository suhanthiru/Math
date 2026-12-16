"""Extension of the degree-nine scalar to polynomial test functions on two legs.
Fixed population: the constant polynomial accounts for possible pair-only offsets.
"""
from localize import *
from model import Block
from condition import transform_matrix

def types(total,ellmax=None):
    for k in range(min(total//3,ellmax if ellmax is not None else total//3)+1):
        d=total-3*k
        for kind in ((1,2) if d%2 else (0,3)):
            r=(d-kind.bit_count())//2
            for sign in (1,-1):
                if r<int(sign==-1):continue
                fs=[s for s in terms(k,sign,r) if s[1]>=0]
                yield k,kind,r,sign,fs

def parts(X,v,N,spec):
    k,kind,r,sign,fs=spec
    q=len(fs)
    nr=q*(q+1)//2
    # Diagonal term is a natural PSD reference metric for the root block.
    D=np.zeros((q,q))
    h,j=np.triu_indices(q)
    B=np.zeros((len(X),nr))
    for t,U,y in legs([None,None,None,X],4):
        f=np.broadcast_to(weight(t,kind),len(X))
        z,w=(factors(t,(r1,r2),sign,r,fs) for r1,r2 in U)
        a=f*zonal(t,U[:1],None,k)/(N-3)
        b=f*zonal(t,U[1:],None,k)/(N-3)
        c=f*zonal(t,U,y,k)
        D+=z.T@((a*v)[:,None]*z)+w.T@((b*v)[:,None]*w)
        for offset in range(0,len(X),640):
            sl=slice(offset,offset+640)
            u=z[sl].T;u1=w[sl].T
            B[sl]+=(u[h]*(a[sl]*u[j]+c[sl]*u1[j])+u1[h]*(b[sl]*u1[j]+c[sl]*u[j])).T
    return B,D

def root_blocks(X,N,d,start,v,ellmax=None):
    specs=list(types(d,ellmax))
    width=sum(len(f)*(len(f)+1)//2 for *_,f in specs)
    out=np.empty((len(X),width))
    bs=[];meta=[];pos=0
    for spec in specs:
        k,h,r,sign,fs=spec
        b=Block(('root',k,h,sign,r),fs,start+pos)
        A,M=parts(X,v,N,spec)
        L=np.linalg.inv(np.linalg.cholesky(M+np.eye(b.dim)*(1e-9*np.trace(M)/b.dim)))
        out[:,pos:pos+b.size]=(A*b.scale)@transform_matrix(b,L).T
        meta.append((spec,L))
        bs.append(b)
        pos+=b.size
    return out,bs,meta

def control():
    # Conditional integration of the local kernels agrees with direct evaluation.
    from fixed import project
    X,w=load(BASE/'scratch/k1420-best.npz')
    r=np.random.default_rng(17607)
    Y=X[3][r.choice(len(X[-1]),120,False)]
    xs,v=project(Y,r.random(len(Y)),N=43,merge=False)
    a=v[-len(Y):]
    for d in [8,9]:
        H,bk,meta=root_blocks(Y,43,d,0,a)
        z=a@H
        print('total',d,'blocks',len(bk),'new coordinates',H.shape[1])
        for b,((k,kind,n,p,f),L) in zip(bk,meta):
            C=Local(k,p,n,kind)
            M,D=C.matrix(xs,v)
            ids=[C.fs.index(u) for u in f]
            want=L@M[np.ix_(ids,ids)]@L.T
            err=abs(b.mat(z)-want).max()
            if err>1.e-6:raise ValueError((b.lam,err))
    print('PASS induced rooted kernels')
if __name__=='__main__':control()
