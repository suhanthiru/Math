"""Primal feasible descent for the affine perturbation program.

The Hessian of -logdet gives Euclidean norm in coordinates
X=U(I+D)U^T with reverse Cholesky factor U. At each step project the
objective derivative onto the null space of the polynomial identities.
Output is a numerical proposal, never an exact certificate.
"""
from directions import *
from math import sqrt
import argparse
RT=sqrt(2.)
def direction_indices(ids,w,t):
    return np.array([(i,j) for i in range(max(w,t))
                     for j in range(i,len(ids) if i<t else w)],dtype=int).T

def group_name(s):
    return int(s[3]) if s.startswith('sos') else 0

class Block:
    def __init__(self,key,ids,width,top,den,U,offset):
        self.key=key; self.dim=len(ids);self.den=den
        self.i,self.j=direction_indices(ids,width,top)
        self.n=len(self.i)
        self.f=np.where(self.i==self.j,1.,RT)
        self.e=(self.i==self.j).astype(np.float64)
        self.sl=slice(offset,offset+self.n)
        self.ri,self.rj,self.nr=self.i,self.j,self.n
        self.U=U.copy()
        self.I=np.eye(len(ids))
    def unpack(self,y):
        B=np.zeros((self.dim,self.dim))
        B[self.i,self.j]=B[self.j,self.i]=y/self.f
        return B
    def transform(self,A,R,initial=False):
        # For each row in A conjugate its symmetric functional by R.
        # At initialization the input describes raw upper triangular elements.
        scales=(self.f**2*self.den) if initial else self.f
        for start in range(0,len(A),max(32,1500000//self.dim**2)):
            a=A[start:start+max(32,1500000//self.dim**2)]
            B=np.zeros((len(a),self.dim,self.dim))
            B[:,self.i,self.j]=B[:,self.j,self.i]=a/scales
            if self.dim==1:
                C=B*(R[0,0]**2)
            else:C=R.T@(B@R)
            a[:]=C[:,self.i,self.j]*self.f
    def update(self,A,step):
        T=self.U@step@self.U.T
        R=la.cholesky((self.I+step)[::-1,::-1],lower=True)[::-1,::-1]
        self.U=self.U@R
        self.transform(A,R)
        return T[self.ri,self.rj]


class Partitioned(Block):
    """Restrict directions in a large SOS matrix to small disjoint
    principal submatrices in whitened coordinates. Keep all diagonal
    directions. The resulting raw changes are checked without this restriction.
    """
    def __init__(self,t,U,m,tile):
        super().__init__(*t,U,m)
        assert self.nr==self.dim*(self.dim+1)//2
        self.parts=[]
        group=(self.dim+tile-1)//tile
        pos=0;terms=[]
        for shift in range(group):
            ix=np.arange(shift,self.dim,group)
            q=len(ix)
            i,j=np.triu_indices(q)
            u=slice(pos,pos+len(i))
            self.parts.append((ix,i,j,u))
            pos+=len(i)
            terms.append((ix[i],ix[j]))
        self.i,self.j=np.hstack(terms)
        self.n=len(self.i)
        self.f=np.where(self.i==self.j,1.,RT)
        self.e=(self.i==self.j).astype(np.float64)
        self.sl=slice(m,m+self.n)
    def fill(self,A,C):
        # Explicitly project the sparse polynomial relations into
        # svec coordinates of the permitted directions.
        C=C.astype(float).tocsr()
        U=self.U
        for s in range(0,self.n,max(8,800000//self.nr)):
            J=slice(s,min(self.n,s+max(8,800000//self.nr)))
            a=self.i[J];b=self.j[J]
            V=U[self.ri[:,None],a]*U[self.rj[:,None],b]
            V+=U[self.rj[:,None],a]*(U[:,b]*(a!=b))[self.ri]
            V/=(self.f[J]*self.den)
            A[:,J]=C@V
    def transform(self,A,R,initial=False):
        assert not initial
        for ix,i,j,u in self.parts:
            S=R[np.ix_(ix,ix)]
            V=A[:,u]
            B=np.zeros((len(A),len(ix),len(ix)))
            B[:,i,j]=B[:,j,i]=V/self.f[u]
            B=S.T@(B@S)
            V[:]=B[:,i,j]*self.f[u]

class Sector:
    def __init__(self,r0,r1,items,Us,C,col,tile=0):
        self.r0=r0;self.r1=r1;self.bounds=slice(r0,r1)
        self.blocks=[];m=0;h=0
        self.start=col;self.edge=None
        for t in items:
            key=t[0]
            b=Partitioned(t,Us[key],m,tile) if tile else Block(*t,Us[key],m)
            b.rawsl=slice(h,h+b.nr);h+=b.nr
            self.blocks.append(b)
            if key=='edge':self.edge=m
            m+=b.n
        self.width=m
        self.raw_width=h
        self.sl=slice(col,col+h)
        self.e=np.concatenate([b.e for b in self.blocks])
        self.A=np.empty((r1-r0+2,m),dtype=np.float64)
        if tile:
            self.A[:2]=0.
            for b in self.blocks:
                s=slice(col+b.rawsl.start,col+b.rawsl.stop)
                b.fill(self.A[2:,b.sl],C[2+r0:2+r1,s])
                if b.dim>90:announce('whitened tiles',b.key,b.nr,b.n)
        else:
            self.A[:2]=C[:2,self.sl].toarray()
            self.A[2:]=C[2+r0:2+r1,self.sl].toarray()
            for b in self.blocks:b.transform(self.A[:,b.sl],b.U,True)
    def constraints(self):
        return self.A[2:]
    def prepare(self,ratio):
        g=np.column_stack((self.A[0]+ratio*self.A[1],self.e,np.zeros_like(self.e)))
        if self.edge is not None:g[self.edge,2]=1
        self.G=g
        M=self.constraints()
        return M@M.T,M@g
    def finish(self,X):
        self.P=self.G-self.constraints().T@X[self.bounds]
        return self.P.T@self.P
    def build(self,z):
        self.L=self.P@z
        spectrum=[]
        for b in self.blocks:
            t=b.unpack(self.L[b.sl]);b.D=t
            spectrum.extend(la.eigvalsh(t,check_finite=False))
        return min(spectrum),max(spectrum)
    def update(self,t,x):
        y=x[self.sl]
        for b in self.blocks:y[b.rawsl]+=b.update(self.A[:,b.sl],t*b.D)

class Program:
    def __init__(self,d,tile=0):
        self.d=d
        C,blocks,Us,self.first=open_map(d)
        # Avoid keeping a second 100-million-entry sparse matrix alive
        # throughout the larger search.  Freeze checks every row afresh.
        self.compact=d>=18
        self.C=C[:2].astype(float,copy=False) if self.compact else C.astype(float,copy=False)
        self.scaling=[]
        self.n=C.shape[1]
        self.x=np.zeros(self.n)
        # All degree-20 three-point invariant monomials correspond
        # to unordered triples of exponents of sum at most 20.
        b=21+sum(1 for a in exponent_vectors(3,20) if a[0]<=a[1]<=a[2])
        self.m=C.shape[0]-2-(d==0)
        self.sectors=[]
        col=0
        for k,l,r in [(0,0,self.m),(2,0,21),(3,21,b),(4,b,self.m)]:
            items=[t for t in blocks if group_name(t[0])==k]
            if not items:continue
            S=Sector(l,r,items,Us,C,col,tile if k==4 else 0)
            self.sectors.append(S)
            self.scaling.extend(np.concatenate([np.full(v.nr,v.den,dtype=float) for v in S.blocks]))
            col+=S.raw_width
            announce('sector',k,l,r,'columns',S.width)
        must(col==self.n,'width')
        self.scaling=np.array(self.scaling)
        self.edge=self.sectors[0].edge
        del C,Us
        self.balance()
    def balance(self):
        # Orthogonalize one identity family at a time. The kernel
        # couples them through common variables, so the full Gram
        # matrix is still needed for the projection.
        H=self.sectors[0]
        for S in self.sectors[1:]:
            B=H.constraints()[S.bounds]
            M=np.concatenate([B,S.constraints()],axis=1)
            scale=la.norm(M,axis=1)
            must(np.all(scale>0),'unsupported polynomial row')
            M/=scale[:,None]
            if self.compact:
                p=np.arange(len(M))
                Q,U=la.qr(M.T,pivoting=False,mode='economic',overwrite_a=True,check_finite=False)
            else:
                Q,U,p=la.qr(M.T,pivoting=True,mode='economic',overwrite_a=True,check_finite=False)
            piv=min(abs(U.diagonal()))
            announce('QR',M.shape,'minimum diagonal',piv)
            must(piv>1.e-15 and len(p)==Q.shape[1],'ill-conditioned polynomial map',piv)
            S.whiten=(p,U,scale)
            B[:]=Q[:H.width].T
            S.constraints()[:]=Q[H.width:].T
            del M,Q
    def value(self):
        Y=self.C@(self.x/self.scaling)
        K=43.99+Y[0]; s=-self.first-Y[1]
        eta=(2.**(1-ETA)+self.x[self.edge] if self.edge is not None else 0.)
        return K/s,eta/s,(np.nan if self.compact else sum(abs(Y[2:]))),K,s

    def advance(self,central,step,pump,growth):
        ratio,eta,*_=self.value()
        L=np.zeros((self.m,self.m))
        G=np.zeros((self.m,3))
        for S in self.sectors:
            a,b=S.prepare(ratio)
            L[S.bounds,S.bounds]+=a;G[S.bounds]+=b
        X=la.solve(L,G,assume_a='pos',check_finite=False)
        D=sum(S.finish(X) for S in self.sectors)
        n=np.sqrt(abs(np.diag(D)))
        must(n[0]>0,'zero objective direction')
        z=np.array([-1/n[0],central/max(1,n[1]),0.])
        # Raise a tiny cut coefficient in the part of the feasible
        # tangent space orthogonal to the objective derivative.
        if self.edge is not None and eta<pump and D[2,2]>0.01:
            z[2]=growth
            z[0]-=growth*D[0,2]/D[0,0]
        spectrum=[S.build(z) for S in self.sectors]
        low=min(v[0] for v in spectrum);high=max(v[1] for v in spectrum)
        a=min(step/max(-low,.005),6./max(high,.005))
        for S in self.sectors:S.update(a,self.x)
        return n[0],a,low,high
def main(o):
    P=Program(o.d,o.tile)
    announce('initial',P.value())
    for k in range(o.steps):
        g,a,l,r=P.advance(o.central,o.step,o.pump,o.growth)
        v,eta,gap,ob,s=P.value()
        announce('iteration',k+1,'value',round(v,12),'eta',format(eta,'.5g'),'residual',('deferred' if P.compact else format(gap,'.4g')),
                 'gradient',format(g,'.4g'),'step',round(a,4),'spectrum',round(l,3),round(r,3))
        np.savez(SAVE/(o.name+'.npz'),x=P.x,d=o.d,tile=o.tile,value=v,iter=k+1)
        if (k+1)%10==0:np.savez(SAVE/(o.name+'-'+str(k+1)+'.npz'),x=P.x,d=o.d,tile=o.tile,value=v,iter=k+1)
        if (SAVE/(o.name+'.stop')).exists():break
        if g<1.e-11:break
        if o.rebalance and (k+1)%o.rebalance==0:P.balance()
    announce('end',P.value())
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('d',type=int)
    parser.add_argument('name')
    for key,value in dict(steps=30,tile=0,central=.35,step=.7,pump=1.e-5,growth=1.2,rebalance=16).items():
        parser.add_argument('--'+key,type=type(value),default=value)
    main(parser.parse_args())
