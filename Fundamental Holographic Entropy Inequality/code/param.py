"""Search for entropy-cone faces with fixed signs and variable coefficients."""
from frac import *
from lift import fmt
from scipy.sparse import csr_matrix
def lowwords(n,Q,A):
    # For an open fixed-sign cell, all geodesic boxes are the same.
    v=take(np.sum(Q,axis=0) if A is None else A)
    N,L,R=terms(v)
    X,lo,hi=window(v)
    assert N==n
    return v,L,R,X,lo,hi

class Param:
    def __init__(self,Q,example=None,pbounds=None,verbose=True):
        self.Q=Q=np.array(Q,dtype=int)
        N=len(Q);self.nc=N
        n=len(Q[0]).bit_length();self.n=n
        n0=time.monotonic()
        v,L,R,X,lo,hi=lowwords(n,Q,example)
        if verbose:print('geom',len(L),len(R),len(X),'vars',N,flush=True)
        self.v=v;self.L=L;self.R=R;self.X=X
        assert all(int(a)==0 or np.all(Q[:,i]==0) or np.any(Q[:,i]) for i,a in enumerate(v))
        assert np.all(Q[:,np.array(v)==0]==0)
        # input axes / output labels linear in parameter vector
        left=Q[:,np.array(v)>0].T
        right=-Q[:,np.array(v)<0].T
        self.left=left;self.right=right
        D={x:i for i,x in enumerate(X)}
        # Force only coordinates constant throughout the chamber. For SB data
        # equal pin coordinates on any input geodesic suffice.
        inc=np.array([[(m>>i)&1 for m,b in L] for i in range(n+1)],np.int16)
        out=np.array([[(m>>i)&1 for m,b in R] for i in range(n+1)],np.int16)
        fixed=np.full((len(X),len(R)),-1,np.int8)
        o=(np.array(X)>0)
        for i,j in it.combinations_with_replacement(range(n+1),2):
            if ((inc[i]^inc[j])@left != (out[i]^out[j])@right).any():continue
            keep=np.all((inc[i]==o)|(inc[j]==o),axis=1)
            rr=out[i]==out[j]
            ix=np.ix_(keep,rr)
            if (fixed[ix]>=0).any():
                assert not ((fixed[ix]>=0)&(fixed[ix]!=out[i,rr])).any()
            fixed[ix]=out[i,rr]
        mask=fixed<0
        self.fixed=fixed
        free=np.full_like(lo,-1)
        free[mask]=np.arange(mask.sum())+N
        self.free=free
        # -1 means fixed absent; -2 means fixed present
        free[fixed==1]=-2
        t=N+int(mask.sum())
        nr=0;J=[];I=[];A=[]
        def row(terms):
            nonlocal nr
            for j,v in terms:
                if v:I.append(nr);J.append(j);A.append(v)
            nr+=1
        ab=[[(j,-int(v)) for j,v in enumerate(a) if v] for a in left]
        bb=[[(j,-int(v)) for j,v in enumerate(a) if v] for a in right]
        for a in ab+bb:row(a)
        for i,r in zip(*np.nonzero(mask)):
            row(bb[r]+[(free[i,r],1)])
        edges=0
        for i,x in enumerate(X):
            for h,c in enumerate(x):
                if not c:continue
                j=D.get(x[:h]+(0,)+x[h+1:])
                if j is None:continue
                edges+=1
                cap=list(ab[h])
                for r in range(len(R)):
                    a=int(free[i,r]);b=int(free[j,r])
                    if a==b:continue
                    if a<0 or b<0:
                        if b<0:a,b=b,a
                        if a==-1:
                            if b==-2:cap.extend((z,-m) for z,m in bb[r])
                            else:cap.append((b,1))
                        else:
                            cap.extend((z,-m) for z,m in bb[r])
                            if b>=0:cap.append((b,-1))
                    else:
                        row([(a,1),(b,-1),(t,-1)])
                        row([(a,-1),(b,1),(t,-1)])
                        cap.append((t,1));t+=1
                row(cap)
        self.matrix=coo_matrix((np.array(A,float),(I,J)),shape=(nr,t)).tocsr()
        self.matrix.eliminate_zeros()
        self.b=np.zeros(nr)
        self.bounds=[(0,None)]*t
        if pbounds is not None:self.bounds[:N]=pbounds
        if verbose:print('built',edges,nr,t,'nnz',self.matrix.nnz,'sec',round(time.monotonic()-n0,2),flush=True)
    def optimize(self,obj,method='highs-ipm',seconds=70,verbose=True,save=None):
        start=time.monotonic();n=self.nc
        cost=np.zeros(self.matrix.shape[1]);cost[:n]=-np.array(obj)
        sol=linprog(cost,A_ub=self.matrix,b_ub=self.b,bounds=self.bounds,method=method,
                    options=dict(time_limit=seconds,threads=1,disp=False))
        if verbose:print('LP result',sol.status,sol.nit,round(time.monotonic()-start,3),flush=True)
        if not sol.success:return None
        self.sol=sol
        z=[Fraction(float(t)).limit_denominator(5000) for t in sol.x[:n]]
        l=math.lcm(*(w.denominator for w in z))
        q=[sum(int(z[i]*l)*int(qi[j]) for i,qi in enumerate(self.Q)) for j in range(self.Q.shape[1])]
        gcd=math.gcd(*q)
        if gcd==0:return None
        q=[int(t//gcd) for t in q]
        if verbose:print('parameters',list(map(str,z)),'q',fmt(q),flush=True)
        return q
def base():
    from peel import orbits,vector
    q=np.array(read('tmp/compE0.json.gz')['vector'])
    m=vector(7,'CD+CF+DF>=C+D+F+CDF')
    return q,np.stack(sorted({tuple(np.array(m)[p]) for p in orbits(7)}))
def main():
    q,m=base()
    for s in map(int,sys.argv[1:]):
        w=m[:s] if s>0 else np.stack([m[:-s].sum(0)])
        Q=np.vstack([q,-w])
        region=Param(Q,2*q-w.sum(0),[(1,1)]+[(0,1)]*len(w))
        for loss in [[0]+[1]*len(w),[0]+[1/(1+3*i) for i in range(len(w))]][:1+(len(w)>1)]:
            res=region.optimize(loss)
            if res:Path(f'tmp/param{s}_{sum(loss)}.json').write_text(json.dumps(res))
if __name__=='__main__':main()
