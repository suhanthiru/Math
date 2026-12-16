"""A second family of four-site PSD constraints rooted at ordered edges.
Apply unprojected spherical harmonics to the auxiliary site. Include independent
offset polynomials times the sum or difference of the two root features.
"""
from globalcuts import *
from localize import terms, factors, legs
from energy import dummy
from atoms import offsets

def specs(total,limit=10):
    for k in range(1,min(total,limit)+1):
        for mode,r in types(total-k):
            if r<0:continue
            for sign in (1,-1):
                base=list(range(r+1))
                b=[f for f in terms(k,sign,r) if f[1]>=0]
                yield k,mode,sign,r,b

def P(x,k):
    for v in gegen(x,k):pass
    return v

def raw(xs,w,N,spec):
    k,mode,s,r,fs=spec
    a=r+1
    d=len(fs)
    dim=a+d
    S=np.zeros((dim,dim))
    ii,jj=np.triu_indices(dim)
    right=ii>=a;left=jj<a;cross=~(left|right)
    A=np.zeros((len(w),len(ii)))
    pts=offsets(xs)
    for l in ([4] if N else [2,3,4]):
        sl=slice(pts[l-1],pts[l])
        C=A[sl]
        for t,U,y in legs(xs,l):
            h=np.broadcast_to(weight(t,mode),len(t))
            T=chebvander((4*t+1)/3,r)
            if N or l==2:
                f=2*h*(1+s*P(t,k))/(math.comb(N-2,2) if N else 1)
                C[:,left]+=f[:,None]*T[:,ii[left]]*T[:,jj[left]]
                S[:a,:a]+=T.T@((w[sl]*f)[:,None]*T)
                if l==2:continue
            if not d:continue
            Z=[factors(t,V,s,r,fs) for V in U]
            u,v=ii[right]-a,jj[right]-a
            if N or l==3:
                f=h/(N-3 if N else 1)
                H=np.zeros_like(Z[0])
                for (p,q),B in zip(U,Z):
                    S[a:,a:]+=B.T@((w[sl]*f)[:,None]*B)
                    H+=B*(f*(P(p,k)+s*P(q,k)))[:,None]
                    for p0 in range(0,len(t),512):
                        j0=slice(p0,p0+512)
                        C[j0,right]+=B[j0,u]*B[j0,v]*f[j0,None]
                C[:,cross]+=T[:,ii[cross]]*H[:,jj[cross]-a]
            if l==4:
                f=h*P(y,k)
                for p0 in range(0,len(t),512):
                    j0=slice(p0,p0+512)
                    F,G=Z[0][j0],Z[1][j0]
                    C[j0,right]+=(F[:,u]*G[:,v]+G[:,u]*F[:,v])*f[j0,None]
    return A,S

def blocks(xs,w,N,total,start,limit=10):
    sp=list(specs(total,limit))
    m=sum((r+1+len(fs))*(r+2+len(fs))//2 for k,mode,s,r,fs in sp)
    Y=np.empty((len(w),m));initial=start
    bs=[];meta=[]
    for spec in sp:
        k,mode,s,r,fs=spec
        b=Block(('harmonic',k,mode,s,r),list(range(r+1+len(fs))),start)
        A,S=raw(xs,w,N,spec)
        L=np.linalg.inv(np.linalg.cholesky(S+np.eye(b.dim)*1.e-10*np.trace(S)/b.dim))
        Y[:,b.pos-initial:b.end-initial]=(A*b.scale)@transform_matrix(b,L).T
        bs.append(b);meta.append((spec,L))
        start=b.end
    return Y,bs,meta

def control():
    from fixed import project
    from itertools import combinations
    # A nonsymmetric real code, with exact angular upper bound 1/2.
    rng=np.random.default_rng(2241)
    R=np.array([(np.eye(5)[i]+s*np.eye(5)[j])*t/np.sqrt(2)
                for i,j in combinations(range(5),2) for s in [-1,1] for t in [-1,1]])
    R=R[rng.choice(len(R),9,replace=False)]
    G=R@R.T
    X=np.array([[G[i,j] for i,j in combinations(S,2)] for S in combinations(range(len(G)),4)])
    w=np.ones(len(X));n=len(G)
    F,z=project(X,w,n,merge=False)
    worst=[0.,0.]
    for spec in specs(9):
        k,mode,s,r,fs=spec
        A,D=raw(dummy(X),w,n,spec)
        H,E=raw(F,z,0,spec)
        want=np.zeros_like(D)
        M=P(G,k)
        for i,j in combinations(range(n),2):
            J=[l for l in range(n) if l!=i and l!=j]
            B=np.zeros((n,len(D)))
            t=G[i,j]
            B[i,:r+1]=chebvander(t*4/3+1/3,r)[0]
            B[j]=s*B[i]
            if fs:B[J,r+1:]=factors(np.full(len(J),t),(G[i,J],G[j,J]),s,r,fs)
            want+=weight(t,mode)*(B.T@M@B)
        b=want[np.triu_indices_from(D)]
        for i,out in enumerate((w@A,z@H)):
            worst[i]=max(worst[i],float(np.max(np.abs(out-b))))
            assert np.max(abs(out-b))<1.e-7,(spec,i,out,b)
    print('PASS rooted harmonic direct comparison at degree 9',len(list(specs(9))),'blocks. max errors',worst)
if __name__=='__main__':control()
