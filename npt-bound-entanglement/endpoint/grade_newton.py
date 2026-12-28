"""Interior log-determinant solver for the three-replica inequalities."""
from grade_curves import *
def cycles(i):
    return 3 if i==0 else 1 if i in (3,4) else 2
def haar(D):
    # a Haar on C^(d*2), b=(U tensor I)a with U independent on d physical.
    # Averaging the singleton b replaces it by I/d tensor its label marginal.
    def reduce(i):
        p=P[i]
        if p[2]==2:return i,1
        t=tuple(p[j] if p[j]!=2 else p[2] for j in (0,1))+(2,)
        return P.index(t),0
    L=np.array([[cycles(P.index(mul(inv(p),q))) for q in P] for p in P])
    out=[]
    for f,t in D.reps:
        g=t[:-1];v=t[-1]
        if f==2:
            h,e=zip(*map(reduce,g))
            s=sum(e)
        else:
            h=g;s=D.k
        out.append(sum(3**(s+sum(map(int,y)))*2**int(r) for y,r in zip(L[:,h],L[:,v])))
    x=np.array(out,np.int64)
    assert not (D.eq@x).any()
    return x/(D.normal@x)
class Center:
    def __init__(self,data,m,init=None):
        D,G,U,H,A=data
        self.D=D;self.A=A
        scale,R,s,V,p=m
        self.p=p;self.R=R;self.scale=scale
        self.Tr=V/s[:,None]
        h=haar(D) if init is None else init
        x=la.lstsq(D.R,h)[0]
        assert la.norm(D.R@x-h)<1.e-7
        self.x=s*(V@x)
        self.dims=sum(b for i,k,b in G)
        self.ops=[]
        for n,a,f,i,j,ids,b in p.ops:
            T=(R[a]*f[None,:,:,None]).transpose(0,3,1,2).copy()
            self.ops.append((n,a,f,i,j,ids,b,T))
        print('initial',p(R@self.x,True),'dim',self.dims,flush=True)
    def solve(self,t,start=None,maxit=90,verbose=1):
        c=self.Tr@(t@self.D.R)
        x=self.x.copy() if start is None else start.copy()
        x*=self.dims/(c@x)
        p=self.p;R=self.R
        starttm=perf_counter()
        for k in range(maxit):
            w=R@x;Y=[];Z=np.empty_like(w)
            g=c.copy();h=np.zeros((len(c),len(c)))
            for n,a,f,i,j,ids,b,T in self.ops:
                M=w[a]*f
                try:L=np.linalg.inv(np.linalg.cholesky(M))
                except np.linalg.LinAlgError:
                    print('lost PD',k,np.linalg.eigvalsh(M).min(),flush=True)
                    return None
                Lt=L.swapaxes(1,2)
                G=Lt@L
                Z[ids]=G[:,i,j]*b[None,:]
                U=L[:,None]@T@Lt[:,None]
                Y.append(U)
                B=U.transpose(1,0,2,3).reshape(len(c),-1)
                g-=np.trace(U,axis1=2,axis2=3).sum(0)
                h+=B@B.T
            try:
                dx=la.solve(h,-g,assume_a='pos')
            except la.LinAlgError:
                print('lost curvature',k,flush=True);return None
            gap=-dx@g
            if gap<1.e-11 and gap>=0:
                # The Euclidean correction uses R.T R = I
                zz=Z+R@(c-R.T@Z)
                print('converged',k,'gap',gap,'least',p(zz,True),'seconds',perf_counter()-starttm,flush=True)
                if p(zz,True)>0:return zz*self.scale,x
                return None
            e=np.concatenate([np.linalg.eigvalsh((u.transpose(0,2,3,1)@dx)).ravel() for u in Y])
            f=c@dx
            if f<0 and e.min()>-1.e-12:
                print('negative ray',k,e.min(),f,flush=True)
                return None
            if verbose and k%5==0:
                print(k,'d',gap,'min',e.min(),'max',e.max(),'slope',f,'norm',la.norm(x),'time',perf_counter()-starttm,flush=True)
            alpha=-.999999/min(-1.e-14,e.min())
            if f<=0 and alpha>1.e8:
                print('unbounded',k,flush=True);return None
            lo=0.;hi=alpha
            for _ in range(55):
                u=.5*(lo+hi)
                if sumfast(e/(1.+u*e))>f:lo=u
                else:hi=u
            x+=min(1.,lo)*dx
            if c@x<0:
                print('negative value',k,c@x,p(R@x,True),flush=True);return None
        print("iteration limit",flush=True)
        return None
def sumfast(x):return x.sum()
def run_newton(n,pairs):
    D,G,U,H,A=data=prep(n,True);m=numerical(data)
    N=Center(data,m);x=None
    for u,v in pairs:
        print("curve",u,v,flush=True)
        t=target(D,u,v)
        out=N.solve(t,x)
        if out is None:continue
        z,x=out
        den,w=exact(A,t@D.R,z)
        obj={'k':n,'frames':[[int(i),K.tolist()] for (i,_,b),K in zip(G,U)],'weights':[[u,v,den,w]]}
        Path(f'work/curve{n}-{u}-{v}.json.gz').write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':
    run_newton(4,[(7,18),(2,5),(41,100),(5,12),(3,7),(9,20)])
