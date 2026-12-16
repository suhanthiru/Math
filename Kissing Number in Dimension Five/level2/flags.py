"""Piecewise two-root tests on projected spheres in dimension 5.

For each oriented pair x,y take z in one of the cells determined by
(t_xz,t_yz). Sum its projected harmonic over this cell. The Gram matrix
of the resulting sums is PSD. We retain its even and odd parts under
interchanging x and y, averaging over an interval of t_xy. These tests
use indicator functions and are additional to the polynomial blocks.
Only numerical discovery in this module. Use flagcheck.py for proof.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import numpy as np
from slices import data,radial
from model import Block,BASE
import json,sys,time
# Sentinel 999/2000 singles out contacts on the 1/128 grid. All interval
# comparisons are left-inclusive and right-exclusive except at 1/2.
BANDS=('-7/8','-13/16','-49/64','-45/64','-1/2','-3/8','-5/16',
       '-17/64','-15/64','-1/8','0','1/8','3/8','23/50','12/25','999/2000')
CELLSETS={
    'small':('-45/64','999/2000'),
    'mid':('-45/64','23/50','999/2000'),
    'four':('-45/64','-1/8','12/25'),
    'five':('-49/64','-45/64','-1/8','999/2000'),
    'six':('-49/64','-45/64','-1/8','23/50','999/2000'),
    'fine':('-13/16','-49/64','-45/64','-1/2','-5/16','-15/64','-1/8','0','1/8','23/50','12/25','999/2000')
}
def values(angles):return np.array([float(F(q)) for q in angles])
def extract(X,cuts,bands):
    rows=list(data(X))
    T=np.concatenate([np.full(len(I),t) for t,I,Q in rows])
    I=np.concatenate([I for t,I,Q in rows])
    s,d,v,h,r=np.hstack([Q for t,I,Q in rows])
    edges=values(cuts)
    def label(a,b):return edges.searchsorted(.5*(a+b),side='right')
    A,B,C,D=label(s,d),label(s,-d),label(v,h),label(v,-h)
    p=1/(2-2*T)
    q=np.divide(1.,2+2*T,where=T!=-1,out=np.zeros_like(T))
    U,V,W=1-q*s*s-p*d*d,1-q*v*v-p*h*h,r-q*s*v-p*d*h
    J=values(bands).searchsorted(T,side='right')
    idx=np.r_[0,np.diff(J).nonzero()[0]+1,len(T)]
    for start,end in zip(idx,idx[1:]):
        L=slice(start,end)
        yield int(J[start]),(T[L],I[L],A[L],B[L],C[L],D[L],U[L],V[L],W[L])
def angular(cell,k):
    T,I,A,B,C,D,U,V,W=cell
    if k<=1:return U**k,V**k,W**k
    H=radial(U,V,W,3,k)
    if T[0]==-1:
        z=T==-1;H[z]=radial(U[z],V[z],W[z],4,k)
    return U**k,V**k,H
def locations(cell,m,odd):
    _,I,A,B,C,D,*_=cell
    def enc(a,b):
        ix=np.minimum(a,b)*m+np.maximum(a,b)
        return ix,np.sign(a-b) if odd else np.ones(len(ix))
    i,p=enc(A,B);j,q=enc(C,D)
    return i,j,p,q
def summarize(cell,w,N,ij,uvw,m):
    i,j,p,q=ij
    u,v,r=uvw
    t=cell[0];b=w[cell[1]]
    s=m*m
    d=np.bincount(i,b*u*p*p,minlength=s)+np.bincount(j,b*v*q*q,minlength=s)
    h=np.bincount(s*i+j,(N-3)*b*r*p*q,minlength=s*s).reshape((s,s))
    active=np.flatnonzero(d>1.e-9)
    y=d[active]
    M=(h+h.T+np.diag(d))[np.ix_(active,active)]
    R=M/np.sqrt(y[:,None]*y[None,:])
    return active,y,R
def scan(X,w,cuts,bands=BANDS,N=43,kmax=3,verbose=False):
    m=len(cuts)+1
    result=[];counts=Counter()
    for b,cell in extract(X,cuts,bands):
        for k in range(kmax+1):
            uvw=angular(cell,k)
            for odd in [0,1]:
                ij=locations(cell,m,odd)
                ix,y,M=summarize(cell,w,N,ij,uvw,m)
                if not len(ix):continue
                v,P=np.linalg.eigh(M)
                nbad=int((v< -1.e-8).sum())
                counts[k,odd]+=nbad
                size=len(ix)*(len(ix)+1)//2
                result.append((b,k,odd,ix.tolist(),nbad,size,float(v[0]),float(y.sum())))
    print('spec',cuts,'blocks',len(result),'coordinates',sum(r[5] for r in result),'indefinite',
          sum(r[4]>0 for r in result),'directions',sum(counts.values()),dict(counts),flush=True)
    print('most negative',[(b,k,o,n,round(l,3)) for b,k,o,_,n,_,l,y in sorted(result,key=lambda r:r[6])[:5]],flush=True)
    if verbose:
        for b,k,o,ix,neg,size,e,y in result:print(b,k,o,len(ix),neg,round(e,5),round(y,3))
    return [(b,k,o,ix) for b,k,o,ix,*extra in result]
def parts(X,config):
    cuts=config['cuts'];bands=config['bands']
    m=len(cuts)+1
    facets=defaultdict(list)
    for b,k,odd,ix in config['blocks']:facets[b].append((k,odd,ix))
    for b,cell in extract(X,cuts,bands):
        for k,o,ix in facets.get(b,()):
            y=locations(cell,m,o)
            z=angular(cell,k)
            yield (b,k,o),ix,cell[1],y,z
def make(X,N,w,filename,start):
    spec=json.loads(Path(filename).read_bytes())
    m=len(spec['cuts'])+1
    n=sum(len(I)*(len(I)+1)//2 for _,_,_,I in spec['blocks'])
    from scipy.sparse import csr_matrix,hstack
    sparse=[];blocks=[];met={};ev=[];pos=start
    for key,ix,I,(i,j,p,q),(u,v,r) in parts(X,spec):
        block=Block(('flag',*key),ix,pos);pos=block.end
        g=len(ix)
        b=w[I]
        diag=np.bincount(i,b*u*p*p,minlength=m*m)+np.bincount(j,b*v*q*q,minlength=m*m)
        scales=np.zeros(m*m)
        scales[ix]=1./np.sqrt(np.maximum(diag[ix],1.e-8))
        lookup=np.zeros(m*m,dtype=np.int32)
        lookup[ix]=np.arange(g)
        l=lookup[i];h=lookup[j]
        a=scales[i]*p;d=scales[j]*q
        P=np.empty((g,g),np.int32)
        P[block.i,block.j]=P[block.j,block.i]=np.arange(block.size)
        values=np.r_[a*a*u,d*d*v,a*d*(N-3)*r*np.where(l==h,2.,np.sqrt(2))]
        pivots=np.r_[P[l,l],P[h,h],P[l,h]]
        U=csr_matrix((values,(np.tile(I,3),pivots)),shape=(len(X),block.size))
        U.eliminate_zeros()
        M=np.zeros((g,g))
        M[block.i,block.j]=M[block.j,block.i]=(w@U)/block.scale
        e=np.linalg.eigvalsh(M)[0];ev.append(e)
        s=max(1.,-e/.4)
        U/=s
        sparse.append(U)
        blocks.append(block)
        met[key]=scales[ix]/np.sqrt(s)
    if pos!=start+n:raise ValueError('missing bands')
    print('flag tests',len(blocks),'variables',n,'min',min(ev),'failing',sum(e<0 for e in ev),flush=True)
    return hstack(sparse,format='csr'),blocks,met
def dual(X,N,spec,H):
    # H maps a key to the PSD matrix in the whole basis of m^2 ordered labels.
    score=np.zeros(len(X))
    for key,ix,I,(i,j,p,q),(u,v,r) in parts(X,spec):
        Y=H[key]
        np.add.at(score,I,p*p*u*Y[i,i]+q*q*v*Y[j,j]+2*(N-3)*r*p*q*Y[i,j])
    return score
if __name__=='__main__':
    f=np.load(sys.argv[1]);X=f['x4'];w=f['w']
    km=int(sys.argv[2]) if len(sys.argv)>2 else 3
    if len(sys.argv)<=3:
        for cuts in CELLSETS.values():scan(X,w,cuts,kmax=km)
    else:
        name=sys.argv[3];cuts=CELLSETS[name]
        res=scan(X,w,cuts,kmax=km)
        result=dict(cuts=cuts,bands=BANDS,blocks=res)
        Path(sys.argv[4]).write_text(json.dumps(result,separators=(',',':')))
