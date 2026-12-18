"""Affine slices of a strictly feasible four-point certificate, for discovery.

Data needed for verification are the actual rational perturbations only.
A slice changes singleton rows, a principal submatrix of each pair tail,
and the SOS matrices on selected polynomial columns. The coefficient map
records sums within monomial orbits. The common degree-nine coefficient
is free in the three-point and four-point identities simultaneously.
"""
from array import array
from collections import defaultdict
from itertools import permutations,combinations,product
from math import comb,prod,lcm
from functools import lru_cache
from pathlib import Path
import sys,time,json,zipfile
import numpy as np
import scipy.sparse as sp
import scipy.linalg as la
import tomar as tm
from tomar import R,V,BASE,one,zero,must,read_data,zone_data,read_dense
SAVE=BASE/'scratch'
CLOCK=time.monotonic()
def announce(*a):print('%.1f'%(time.monotonic()-CLOCK),*a,flush=True)
# References to constant squares that are kept out of the optimization.
# Values indicate the negative binary exponent of the constant reserved.
RESERVE={'sos2_1':31,'sos3_1_1':30,'sos4_1_5':33}
ETA=41
def exponent_vectors(n,d):
    if n==0:
        yield ();return
    for a in range(d+1):
        for b in exponent_vectors(n-1,d-a):yield (a,)+b
def orbits(k,d,offset):
    edges=list(combinations(range(k),2))
    group=[tuple(edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges)
           for p in permutations(range(k))]
    index={}
    for e in exponent_vectors(len(edges),d):
        if e in index:continue
        for perm in group:
            index[tuple(e[i] for i in perm)]=offset
        offset+=1
    return index,offset
def allorbits(d):
    # Rows 0 and 1 record the changes in the objective and first union.
    H={};m=2
    for k in range(2,5):H[k],m=orbits(k,20 if k<4 else d,m)
    return H,m
def packed_inverse(A,ids,full):
    # Take a reverse Cholesky factor in the selected ordering. When full
    # is false the omitted coordinates are constant and never interact
    # with the varying part. Keep only the Schur-complement factor.
    chosen=set(ids)
    order=ids+[i for i in range(len(A)) if i not in chosen]
    q=len(ids)
    H=A[np.ix_(order[::-1],order[::-1])]
    U=la.cholesky(H,lower=True,check_finite=True)[::-1,::-1]
    if full:
        must(q==len(A),'mixed basis')
        return U
    return U[:q,:q]
def matrix(z,tag):
    A=np.asarray(read_dense(z,tag),dtype=np.float64)*2.**-256
    if tag in RESERVE:A[0,0]-=2.**-RESERVE[tag]
    return A
class Ledger:
    def __init__(self,d):
        self.d=d
        self.J,self.m=allorbits(d)
        self.blocks=[]
        self.row=array('i'); self.values=array('q');self.wide={}; self.ptr=[0]
        self.whitening={};self.base=0
    def register(self,name,ids,width,top,U,D):
        n=len(ids)
        positions=[(i,j) for i in range(max(top,width)) for j in range(i,n if i<top else width)]
        self.blocks.append((name,ids,width,top,D))
        self.whitening[name]=U.copy()
        return positions
    def append(self,Z):
        for i,v in sorted(Z.items()):
            if not v:continue
            if abs(v)>=2**63:
                self.wide[len(self.values)]=v
                v=0
            self.row.append(i);self.values.append(v)
        self.ptr.append(len(self.row))
    def fold(self,Z,k,P,scale):
        J=self.J[k]
        n=comb(k,2)
        for exp,c in P.terms():
            Z[J[tuple(map(int,exp[:n]))]]+=scale*int(c)
    def save(self,path):
        s=json.dumps(self.blocks,separators=(',',':'))
        must(self.row.itemsize==4 and self.values.itemsize==8,'sparse integer array widths')
        np.savez_compressed(path,d=self.d,m=self.m,blocks=s,row=np.frombuffer(self.row,np.int32),
                            wide=json.dumps(self.wide),val=np.frombuffer(self.values,np.int64),ptr=np.array(self.ptr,np.int32),
                            first=self.base,**self.whitening)
        announce('saved',path.name,'rows',self.m,'columns',len(self.ptr)-1,
                 'nnz',len(self.row),'blocks',len(self.blocks))
    def edged(self):
        if self.d<9:return
        self.register('edge',[0],1,0,np.array([[2.**(-ETA/2)]]),1)
        a,b,c,d,e,f=V
        h=(1-2*a)*a**4*(3+4*a)**2
        Z=defaultdict(int)
        self.fold(Z,3,h*(b-c)**2,3)
        self.fold(Z,4,h*(b-d)*(c-e),12)
        self.append(Z)
    def kernels(self,z):
        poly=read_data(14)
        u,v,x,y,r,w=V
        for a,b in sorted(set((a,b) for a,b,i,j in poly)):
            if b and a+b>self.d:continue
            tag=f'{a}_{b}'
            keys=range(b%2,a-b+1,2)
            top=int(b==0)+int(a==0)
            # (size, radial degree, frame index)
            basis=([(0,0,0)] if a==0 else [])+([(1,0,0)] if b==0 else [])
            basis.extend((2,l,h) for l in range((20-a-b)//2+1) for h in keys)
            width=top+sum(2*l+a+b<=self.d for k,l,h in basis if k==2) if self.d else top
            size=len(basis) if top else width
            if size==0:continue
            ids=list(range(size))
            A=matrix(z,tag)
            must(A.shape[0]==len(basis),'basis count',tag)
            D=lcm(*(t.denominator for h in keys for j in keys for t in poly[a,b,max(h,j),min(h,j)].values()))
            slots=self.register(tag,ids,width,top,packed_inverse(A,ids,top>0),D)
            @lru_cache(None)
            def angular(h,j,k,s,t):
                # Canonical embeddings for the union. The ordered
                # multiplicities are applied below, after folding.
                I=one()
                if k==1:args=(I,I,I,I,I,I)
                elif k==2 and s==t==1:args=(I,I,u,u,u,u)
                elif k==2 and s==1:args=(I,u,I,u,I,u)
                elif k==3 and s==1:args=(I,x,u,v,u,v)
                elif k==2:args=(u,u,I,u,u,I)
                elif k==3:args=(u,v,I,v,u,x)
                else:args=(u,w,v,x,y,r)
                U,W,c1,c2,c3,c4=args
                X=(c1+c2+c3+c4,c1+c2-c3-c4,c1-c2+c3-c4,c1-c2-c3+c4,
                   2*(1+U),2*(1-U),2*(1+W),2*(1-W))
                Y=zero()
                for z0,q,f in zone_data(poly,a,b,h,j):
                    Y.iadd(int(z0*D)*prod((l**e for l,e in zip(X,q+f) if e),start=one()))
                return Y,U,W
            for i,j in slots:
                s,p,h=basis[i];t,q,l=basis[j]
                Z=defaultdict(int)
                if s==0:
                    if t==0:Z[0]=D
                    elif t==1:Z[1]=2*D
                    else:Z[self.J[2][(q,)]]=2*D
                else:
                    for k in range(t,s+t+1):
                        P,U,W=angular(h,l,k,s,t)
                        T=P*U**p*W**q
                        mult=comb(k,t)*comb(t,s+t-k)*(2 if i!=j else 1)
                        if k==1:Z[1]+=int(T.coeffs()[0])*mult
                        else:self.fold(Z,k,T,mult)
                if 1 in Z:self.base+=A[i,j]*(Z[1]/D)
                self.append(Z)
            angular.cache_clear()
        announce('kernel map',len(self.blocks),'columns',len(self.ptr)-1,
                 'R1',self.base,'equality count',self.m-2)

    def soss(self,z):
        for k in [2,3,4]:
            if k==4 and self.d<9:continue
            d=20 if k<=3 else self.d
            n=comb(k,2);ok=tm.square_weights(k)
            tags=sorted(p[6:-4] for p in z.namelist() if p.startswith('dense_sos'+str(k)))
            def code(t):
                return sum(int(r)<<(5*i) for i,r in enumerate(t))
            J={code(u):v for u,v in self.J[k].items()}
            count=0
            for tag in tags:
                sets=list(tm.polyfile(z,k,tag,ok))
                m=len(sets[0][2])
                select=[i for i in range(m) if all(not Y[i] or 2*max(map(sum,Y[i]))+int(e.total_degree())<=d
                                                   for e,g,Y in sets)]
                if not select:continue
                A=matrix(z,tag)
                must(A.shape[0]==m,'SOS basis count')
                U=packed_inverse(A,select,False)
                D=lcm(*(g for e,g,Y in sets))
                rows=self.register(tag,select,len(select),0,U,D)
                # Accumulate the square coefficients by the orbit of
                # the monomial multiplied by the invariant prefactor.
                @lru_cache(None)
                def fold(ei,a):
                    p=defaultdict(int)
                    for b,v in weights[ei]:
                        p[J[a+b]]+=v
                    return tuple((i,j) for i,j in p.items() if j)
                table=[];weights=[]
                for e,g,Y in sets:
                    weights.append([(code(r[:n]),int(v)*(D//g)) for r,v in e.terms()])
                    table.append([[(code(r[:n]),v) for r,v in Y[i].items()] for i in select])
                for p,q in rows:
                    Z=defaultdict(int)
                    for t,Y in enumerate(table):
                        for a,x in Y[p]:
                            for b,y in Y[q]:
                                s=a+b
                                c=x*y*(1 if p==q else 2)
                                for r,v in fold(t,s):Z[r]+=c*v
                    self.append(Z)
                fold.cache_clear()
                count+=len(rows)
                if k==4 and len(select)>30:announce('included',tag,len(select),'from',m,'columns',len(rows))
                del A,U,sets
            announce('SOS size',k,'columns',count,'nnz so far',len(self.row))
def generate(d,file):
    must(d==0 or 9<=d<=20,'variation degree')
    H=Ledger(d)
    with zipfile.ZipFile(tm.DEFAULT) as z:
        H.kernels(z);H.edged();H.soss(z)
    H.save(file)
def open_map(d,exact=False):
    file=SAVE/('directions'+str(d)+'.npz')
    if not file.exists():generate(d,file)
    a=np.load(file,allow_pickle=False)
    C=sp.csc_matrix((a['val'],a['row'],a['ptr']),shape=(int(a['m']),len(a['ptr'])-1))
    blocks=json.loads(str(a['blocks']))
    changes=json.loads(str(a['wide']))
    if changes:
        C=C.astype(float)
        if exact:C.data=a['val'].astype(object)
        for i,v in changes.items():C.data[int(i)]=v
    return C,blocks,{key:a[key] for key,*_ in blocks},float(a['first'])
if __name__=='__main__':
    d=int(sys.argv[1])
    generate(d,SAVE/('directions'+str(d)+'.npz'))
