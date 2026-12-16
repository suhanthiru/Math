"""Condition on the size N by inducing all lower moments from quadruples.

For active samples of size four with weights w4 summing to binom(N,4),
the induced weight of a k-face is w4 / binom(N-k,4-k).
Nonconstant singleton features for (a,0) can be expressed as pair sums
when cardinality is fixed, and constant rows are redundant.
"""
import sys, math, time
from support import *
from condition import *
from ipm import Cone,Rows,solve
from multiplier import append_blocks
from itertools import combinations
from numpy.polynomial.chebyshev import chebvander

def subs(k):
    ed=list(combinations(range(4),2))
    return [[ed.index((i,j)) for i,j in combinations(K,2)] for K in combinations(range(4),k)]
def project(X,w,N=43,merge=True):
    a=[np.empty((1,0))];v=[np.array([float(N)])]
    w4=w*(math.comb(N,4)/w.sum())
    for k in [2,3]:
        Y=np.concatenate([X[:,ids] for ids in subs(k)])
        y=np.tile(w4/math.comb(N-k,4-k),len(subs(k)))
        if merge:
            Y,inv=np.unique(np.sort(Y,axis=1),return_inverse=True,axis=0)
            y=np.bincount(inv,y)
        a.append(Y);v.append(y)
    return a+[X],np.concatenate(v+[w4])

def compress_pair(X,w,d):
    # Approximate only for diagnostics. Interpolate at shifted Chebyshev nodes.
    xs=np.cos(np.pi*(np.arange(d+1)+.5)/(d+1))
    mom=chebvander((4*X[:,0]+1)/3,d).T@w
    return ((3*xs-1)/4)[:,None], np.linalg.solve(chebvander(xs,d).T,mom)

def compress_triple(X,w,d):
    from quadrature import basis,thin
    B=basis(X,d)
    ids,wnew=thin(B,w,6600,np.random.default_rng(71316))
    return X[ids],wnew

def reducer(K):
    blocks=[];index=[];n=0
    for b in K.blocks:
        mask=np.array([l==2 for l,j,i in b.basis])
        pair=Block(b.lam,[x for x in b.basis if x[0]==2],n)
        blocks.append(pair);n=pair.end
        index.extend(b.pos+np.flatnonzero(mask[b.i]&mask[b.j]))
    assert len(index)==n
    return blocks,np.array(index)
def pairbasis(K,L):
    return [q[-n:,-n:] for b,q in zip(K.blocks,L) for n in [sum(t[0]==2 for t in b.basis)]]
def assess(name,d1,d2,N):
    xs,w=load(BASE/'scratch'/(name+'.npz'))
    K=Kernel(d1,d2)
    blocks,ix=reducer(K)
    print('kernel',d1,d2,K.n,'reduced',len(ix),flush=True)
    a,v=project(xs[3],w[-len(xs[3]):],N)
    print('induced',list(map(len,a)),'B',v@cuts(a),'new B',v@cuts(a,lambda t:(1-2*t)*t*t*(2+8*t+7*t*t)**2),flush=True)
    for s,(p,q) in enumerate(zip(offsets(a),offsets(a)[1:]),1):
        print('mass',s,v[p:q].sum(),'goal',math.comb(N,s))
    L=equilibrate(K,xs,w)
    if len(a[1])>100:
        A,B=offsets(a)[1:3]
        a[1],w2=compress_pair(a[1],v[A:B],d2)
        v=np.r_[v[:A],w2,v[B:]]
    t=time.monotonic()
    u=K.moment(a,v,threads=2)
    print('elapsed',time.monotonic()-t)
    z=scaled_u(K,L,u)[ix]
    vals=[np.linalg.eigvalsh(b.mat(z)) for b in blocks]
    print('min eig',np.percentile(np.concatenate(vals),[0,1,5,10,25,50,75,100]))
    print('negative counts',sum(np.min(r)<0 for r in vals),sum(np.sum(r<0) for r in vals))
    print('worst',sorted([(float(np.min(r)),b.lam) for r,b in zip(vals,blocks)])[:5])
if __name__=='__main__':assess(sys.argv[1],*map(int,sys.argv[2:5]))
