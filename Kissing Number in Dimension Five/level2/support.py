"""Symmetry reduction and positive quadrature on the given atom list."""
from atoms import *
from itertools import permutations, combinations_with_replacement
import scipy.linalg as la
def canonical(s,X):
    # use a lexicographic maximum with all relabellings; keep original dyadic entries
    ind=list(combinations(range(s),2))
    perms=np.array([[ind.index(tuple(sorted((p[i],p[j])))) for i,j in ind] for p in permutations(range(s))])
    best=X.copy()
    for p in perms[1:]:
        v=X[:,p]
        eq=np.ones(len(v),bool);gt=np.zeros(len(v),bool)
        for a,b in zip(v.T,best.T):
            gt|=eq & (a>b)
            eq&=a==b
        best[gt]=v[gt]
    return best
def coalesce(xs,w,dec=10):
    out=[xs[0]]
    ws=[w[:1]]
    for s,(x,a,b) in enumerate(zip(xs[1:],offsets(xs)[1:],offsets(xs)[2:]),2):
        X=canonical(s,x)
        _,i,inv=np.unique(np.round(X,dec),axis=0,return_index=True,return_inverse=True)
        out.append(X[i])
        ws.append(np.bincount(inv,w[a:b]))
    return out,np.concatenate(ws)
def save(name,xs,w,**kw):
    np.savez(name,x2=xs[1],x3=xs[2],x4=xs[3],w=w,**kw)
def load(name):
    with np.load(name,allow_pickle=False) as z:return [np.zeros((1,0)),z['x2'],z['x3'],z['x4']],z['w']

if __name__=='__main__':
    xs,w=coalesce(*published())
    stats(xs,w)
    for s,X in enumerate(xs[1:],2):
        print('s',s,'count half', np.bincount(np.sum(X==.5,axis=1)))
        a,b=np.unique(X,return_counts=True)
        print('main values',[(round(float(a[j]),6),int(b[j])) for j in np.argsort(-b)[:8]])
        print('n free',np.bincount(np.sum(~np.isin(X,[-1,-.75,-.5,-.25,0,.25,.5]),axis=1)))
    save(BASE/'scratch/merged.npz',xs,w)
