"""Three marked sites, one extension. Numerical row construction.
See tristarcheck.py for independent exact verification.
All bins use the *actual* three mutual inner products of the root triple.
"""
import json,sys,itertools
from pathlib import Path
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from collections import Counter
E=list(itertools.combinations(range(4),2))
def ix(i,j):return E.index(tuple(sorted((i,j))))
D=128
A=999**2
B=2000**2
def params(T):
    # K and S, the projected cosine upper bound S/1000.
    H=D+T
    K=np.full(T.shape,4,np.int64)
    S=np.zeros(T.shape,np.int64)
    for n in [4,3,2,1]:
        K[4*n*A*D>(n+1)*H*B]=n-1
    pos=4*A*D<=H*B
    den=np.where(pos,(D+2*T)*B,2*(H*B-2*A*D))
    num=(H*B-4*A*D)*1000
    good=K>=2
    S[good]=-((-num[good])//den[good])
    K[pos]=np.where(S[pos]<=200,6,7)
    assert np.all((S[good]>=-1000)&(S[good]<=251))
    return K,S

def triple(t,u,v):
    # Exact lower/upper bounds on the removed product via the adjugate.
    det=D**3+2*t*u*v-D*(t*t+u*u+v*v)
    assert min(det,default=0)>=0
    M=D*D*3-t*t-u*u-v*v
    P=M.copy();N=np.zeros_like(P)
    for x in (u*v-D*t,t*v-D*u,t*u-D*v):
        P+=2*np.maximum(x,0)
        N+=2*np.minimum(x,0)
    L=D*(A*P+B//4*N)
    H=D*(B//4*P+A*N)
    den=det*B
    k=np.minimum.reduce([params(r)[0] for r in (t,u,v)])
    # Prove < 1/2 for at most five, < 3/10 for at most four.
    for h,j in [(5,2),(4,3)]:
        ok=(den>0)&(H<den)&(L*2<=den)
        if j==2:ok&=den-2*L<den-H
        else:ok&=5*(den-2*L)<3*(den-H)
        k[ok]=np.minimum(k[ok],h)
    for h in [3,2,1,0]:
        r=h+1
        ok=(den>0)&((2*L>den) if h==3 else (2*r*L>(r+1)*den))
        k[ok]=np.minimum(k[ok],h)
    return k

def tests(X,cuts):
    # Output a family, bin numbers, and one integer per atom and mark.
    m=40
    I=(D*X).astype(np.int64)
    assert np.all(I==D*X) and np.all((I>=-D)&(2*I<=D))
    f=1+len(cuts)
    def interval(a):return np.searchsorted(cuts,a,side='right')
    for x,y,z,w in itertools.permutations(range(4),4):
        if x>y:continue
        t,u,v,a,b,c=(I[:,ix(*e)] for e in [(x,y),(x,z),(y,z),(x,w),(y,w),(z,w)])
        h,j,k=map(interval,(t,u,v))
        ids=(h*f+np.minimum(j,k))*f+np.maximum(j,k)
        # Single root z. Pair x,y. For the symmetric three-root test use
        # each triple once, with its first two indices smaller than z.
        yield 'star',ids,14-(u==64).astype(np.int64)-(v==64)-m*(c==64)
        K,S=params(t)
        common=(a==64)&(b==64)
        inside=(u==64)&(v==64)
        yield 'pair',ids,K-inside-m*common
        if y<z:
            jt=np.sort(np.stack([h,j,k],axis=0),axis=0)
            address=(jt[0]*f+jt[1])*f+jt[2]
            yield 'all',address,3*(triple(t,u,v)-m*(common&(c==64)))
        g=D*D-t*t
        r=g*D-D*(u*u+v*v)+2*t*u*v
        p=g*D-D*(a*a+b*b)+2*t*a*b
        Z=g*c-D*(u*a+v*b)+t*(u*b+v*a)
        active=(K>=2)&(r>0)
        assert np.all((r>=0)&(p>=0)&(Z*Z<=r*p))
        for side,sign in [('forward',1),('back',-1)]:
            hit=common&(sign*Z>0)&active
            sel=active&(~inside if sign==1 else True)
            # A new site at the pole rules out a full K-site code in
            # a cap excluding the open polar region. The marked z is
            # counted among the K-1 sites for the forward cap.
            test=np.where(S>=0,(sign*Z>=0)|(10**6*Z*Z<=S*S*r*p),
                                   (sign*Z>0)&(10**6*Z*Z>=S*S*r*p))
            inc=inside if sign==1 else 0
            valid=((K==2)&(S< -500))|((K==3)&(3*S< -1000))|((K==4)&(S<0))|(K>=6)
            yield side+'cover',ids,(K-1-inc-m*(common&(p>0)&test))*active*valid
            for cap in (2,3,4,5):
                if cap<=3:in_cap=cap*1000*Z*Z>(1000+(cap-1)*S)*r*p
                elif cap==4:in_cap=1000*Z*Z>np.maximum(0,S)*r*p
                else:in_cap=10**6*Z*Z>np.maximum(0,S)**2*r*p
                yield side+str(cap),ids,(cap-1-m*(hit&in_cap))*sel*(K>=cap)
NAMES=['star','pair','all']+[s+t for s in ['forward','back'] for t in ['cover','2','3','4','5']]
def rows(X,cuts,spec=None):
    f=(1+len(cuts))**3
    k=len(NAMES)*f
    if spec is None:
        ix=np.arange(k,dtype=np.int32);width=k
    else:
        width=len(spec);ix=np.full(k,-1,np.int32)
        for i,(s,b) in enumerate(spec):ix[NAMES.index(s)*f+b]=i
    R=[];C=[];V=[]
    for tag,b,y in tests(X,cuts):
        c=ix[NAMES.index(tag)*f+b]
        I=np.nonzero((c>=0)&(y!=0))[0]
        R.append(I.astype(np.int32));C.append(c[I]);V.append(y[I].astype(np.int32))
    M=coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),
                 shape=(len(X),width)).tocsr()
    M.eliminate_zeros()
    return M
def make(X,N,v,tot,path):
    assert N==43
    spec=json.loads(Path(path).read_bytes())
    M=rows(X,spec['cuts'],spec['terms'])
    scale=1./np.maximum(tot*.001,.5*(np.abs(M).T@v))
    Q=M.multiply(scale).tocsr()
    print('triple unscaled',M.shape,'minimum scaled',min(Q.T@v),'negative',sum(Q.T@v<0),flush=True)
    return Q,scale,spec
def dual(X,spec,coef):
    return rows(X,spec['cuts'],spec['terms'])@coef
def select(src,dest,cuts,count):
    f=(1+len(cuts))**3
    Z=np.load(src);X=Z['x4'];w=Z['w'];w=w/w.sum()
    assert len(X)==len(w)
    print('triple bins',cuts,flush=True)
    M=rows(X,cuts)
    mean=M.T@w
    mass=np.abs(M).T@w
    high=M.max(axis=0).toarray().ravel();low=M.min(axis=0).toarray().ravel()
    neg=(mean< -1.e-14)
    joint=(low<0)&(high>0)
    for tag in NAMES:
        region=slice(NAMES.index(tag)*f,(NAMES.index(tag)+1)*f)
        print(tag,'total',sum(low[region]<0),'negative',sum(neg[region]),
              'worst',np.argmin(mean[region]),np.min(mean[region])/12,flush=True)
    order=np.argsort(mean/np.sqrt(mass+.00002))
    selected=order[(neg&joint)[order]][:count]
    terms=[(NAMES[i//f],int(i%f)) for i in selected]
    print('active',M.shape,M.nnz,'negative',sum(neg),'no positive',sum(neg&~joint),
          'worst',mean[order[0]]/12,'saved',len(terms),flush=True)
    if terms:
        Path(dest).write_text(json.dumps(dict(cuts=cuts,terms=terms),separators=(',',':')),encoding='ascii')
if __name__=='__main__':
    src,dest,n,*extra=sys.argv[1:]
    cuts=list(map(int,extra)) or [-90,-64,-42,-26,-16,0,24,48,62,64]
    select(src,dest,cuts,int(n))
