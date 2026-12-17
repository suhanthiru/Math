"""Per-edge shared contact counts and the opposite-edge inequalities.
Numerical features for conditional.py and its pricing problem on a dyadic grid.
Exact independent replay in oppositeverify.py.
"""
from math import comb
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix,csr_matrix
E=list(combinations(range(4),2))
a=999/2000
def limit(t):
    for K in range(4):
        h=K+1
        if 4*h*a*a>(h+1)*(1+t):return K
    if t<4*a*a-1:return 4
    return 6 if (1+t-4*a*a)/(1+2*t)<=.20 else 7
def tests(t,r):
    # A + B*Q + C(r)*P at the marked inner product t.
    K=limit(t)
    if not K:return
    def make(name,A,B,C):
        return name,A,B,np.broadcast_to(C,len(r))
    if K==1:
        yield make('max',1,-1,0)
        return
    yield make('rank',0,(K-1)/2,-1)
    for j in range(1,K):
        yield make('int'+str(j),j*(j+1)/2,-j,1)
    L=2*a*a/(1+t);H=.5/(1+t)
    # Diameter lower bounds for q>=j common points. When q>=4
    # strict negative inner products force one edge in the gap.
    if L>.5:
        s=(.5-L)/(1-L)
        if K>=3:
            f3=L+(1-L)*(2*s*s-1)
            yield make('three',0,K-1,2*(K-2)*(r>=f3)-2*(K-1))
        if K>=4:
            f4=(2*L-1)/(3-4*L)
            u=(4*H-1)/3
            yield make('four',0,3,(r>=f4)*1.-3.)
            if u<.5:
                yield make('opposite',0,1,2.*((r>=f4)&(r<=u))-1.)
    s=(.5-L)/(1-L if L>.5 else 1-H)
    # For projected directions with mutual product <=s, count
    # very negative edges via the matching, forest and degree tests.
    b=(r-L)/(1-L)
    if K>=3:
        yield make('match',0,.5,-1.*((b<0)&(2*b*b>1+s)))
    if K>=4:
        yield make('forest',0,(K-1)/K,-1.*(b<=-.753))
        yield make('twice',0,1,-1.*((b<0)&(3*b*b>1+2*s)))
def features(X,N):
    m=N-2;z=comb(m,2)
    Q=2*X>=2*a
    grid=np.arange(-128,65)/128
    if (X.min()<-1 or X.max()>.5 or np.any(128*X!=np.rint(128*X))):
        raise ValueError('expect grid 128')
    ix=(128*X).astype(np.int16)+128
    marks=np.zeros(ix.shape,np.int8)
    for j,(u,v) in enumerate(E):
        for k in set(range(4))-{u,v}:
            i1=E.index(tuple(sorted((u,k))));i2=E.index(tuple(sorted((v,k))))
            marks[:,j]+=Q[:,i1]&Q[:,i2]
    ids=np.argsort(ix.ravel(),kind='stable')
    offsets=np.searchsorted(ix.ravel()[ids],np.arange(len(grid)+1))
    data=[];rows=[];cols=[];labels=[]
    for t,beg,end in zip(grid,offsets,offsets[1:]):
        if not limit(t):continue
        ids1=ids[beg:end]
        site=ids1//6
        r=ix[site,5-ids1%6]
        u=marks.ravel()[ids1]
        for name,A,B,C in tests(t,grid):
            val=A+B*m/2*u+z*(u==2)*C[r]
            I=np.nonzero(val)[0]
            rows.append(site[I].astype(np.int32))
            cols.append(np.full(len(I),len(labels),np.int32))
            data.append(val[I])
            labels.append((int(128*t),name))
    M=coo_matrix((np.concatenate(data),(np.concatenate(rows),np.concatenate(cols))),
                 shape=(len(X),len(labels))).tocsr()
    M.eliminate_zeros()
    return M,labels
def make(X,N,v,tot):
    M,labels=features(X,N)
    peak=M.max(axis=0).toarray().ravel()
    negative=M.min(axis=0).toarray().ravel()
    idx=(peak>0)&(negative<0)
    print('opposite',M.shape,'active',sum(idx),'absent positive',sum((negative<0)&(peak==0)),flush=True)
    # Rows with no positive values expose a face, and are handled
    # separately. Never claim a feasible witness without checking them.
    I=np.where(idx)[0];M=M[:,I]
    mean=(np.abs(M).T@v)/tot
    den=1./(tot*np.maximum(.0002,.15*mean))
    Y=M.multiply(den).tocsr()
    h=Y.T@v
    print('opposite violated',sum(h<0),'minimum',h.min(),labels[I[np.argmin(h)]],flush=True)
    return Y,I,den,len(labels)
def dual(X,N,co):
    return features(X,N)[0]@co
if __name__=='__main__':
    import sys
    for path in sys.argv[1:]:
        d=np.load(path);X=d['x4'];v=d['w'];N=43;tot=comb(N,4)
        v=v[-len(X):];v=v*(tot/v.sum())
        print(path,len(X))
        Y,I,den,m=make(X,N,v,tot)
        M,L=features(X,N)
        a0=M.T@v/tot*comb(43,2)/6
        for key in dict.fromkeys(k for t,k in L):
            sel=[i for i,(t,k) in enumerate(L) if k==key]
            print(key,len(sel),'reject',sum(a0[sel]<-1.e-12),'min',min(a0[sel]),'angle',L[sel[np.argmin(a0[sel])]][0],flush=True)
