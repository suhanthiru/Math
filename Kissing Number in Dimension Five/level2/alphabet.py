"""Complete four-site supports on small inner-product alphabets. Numerical only."""
from math import comb
from itertools import combinations_with_replacement,permutations,product
from pathlib import Path
from fractions import Fraction as F
from scipy.optimize import linprog
import numpy as np
import sys,time
from grid import valid
from support import BASE,save,canonical

def poly(x,m,h):
    a=np.ones_like(x);b=x
    out=[a,b]
    for i in range(1,h):
        a,b=b,((2*i+m-2)*x*b-i*a)/(i+m-2)
        out.append(b)
    return np.array(out)
def linear(t,d):
    H=poly(t,5,d)[1:]
    opt=linprog(-np.ones(len(t)),-H,np.ones(d),method='highs')
    if not opt.success:return 1000,np.ones(len(t))/len(t)
    return 1-opt.fun,opt.x/(-opt.fun)
def allrows(labels,D=256):
    # Opposite edges are paired. The S4 action permutes the three
    # pairs and swaps within an even number of pairs. Thus sort the
    # pairs and retain the two possible parities for strictly unequal
    # endpoints. If either member can be swapped freely one parity suffices.
    pairs=list(combinations_with_replacement(labels,2))
    q=np.array(list(combinations_with_replacement(pairs,3)),dtype=np.int64)
    alt=q[np.all(q[:,:,0]!=q[:,:,1],axis=1)].copy()
    alt[:,0,:]=alt[:,0,::-1]
    a=np.concatenate([q,alt])
    v=np.column_stack([a[:,0,0],a[:,1,0],a[:,2,0],a[:,2,1],a[:,1,1],a[:,0,1]])
    return v[valid(v,D)]
def align(X,I,p,n=12):
    w=p[I].prod(1)
    # Adjust by orbit size of a row. Orientations do not change averages
    # and this first-stage heuristic is used only for row scaling.
    w/=w.sum()
    for j in range(n):
        new=np.bincount(I.ravel(),np.repeat(w,6),minlength=len(p))/6
        c=p/np.maximum(1.e-10,new)
        w*=(c[I].prod(1))**.35;w/=w.sum()
    return w
def make(label,vals,D=256,N=43):
    z=np.array(vals,dtype=np.int64)
    if not np.all(np.diff(z)>0) or min(z)<=-D or max(z)>D//2:raise ValueError('range')
    t=z/D
    print(label,len(t),'nodes',t,flush=True)
    limits=[];p=[]
    for d in (6,10,14,22,30):
        n,v=linear(t,d)
        limits.append(round(float(n),6));p.append(v)
    print('two-point upper 6,10,14,22,30',limits,flush=True)
    p=np.mean(p[1:],0);p=.93*p+.07/len(p)
    x=allrows(z,D)
    print('admissible 4-orbits',len(x),flush=True)
    ind=np.searchsorted(z,x)
    q=align(x,ind,p)
    X=x/D
    if not len(X)>20000:
        assert len(np.unique(canonical(4,X),axis=0))==len(X)
    # A small uniform mass stabilizes the interior-point initialization.
    q=q*.985+.015/len(q)
    xs=[np.empty((1,0)),t[:,None],np.empty((0,3)),X]
    w=np.r_[N,p*comb(N,2),q*comb(N,4)]
    save(BASE/'scratch'/(label+'.npz'),xs,w)
    return X,q
if __name__=='__main__':
    if sys.argv[1]=='preset':
        for name,vals in {
            'a5':[-192,-112,-64,12,128],
            'a6':[-192,-128,-86,-43,14,128],
            'b6':[-199,-107,-62,-11,31,128],
            'a7':[-200,-184,-111,-65,-31,17,128],
            'a8':[-202,-189,-108,-64,-38,0,31,128],
            'b8':[-212,-187,-128,-86,-64,-27,24,128],
            'a9':[-212,-192,-128,-96,-64,-36,0,32,128],
        }.items():make(name,vals)
    else:make(sys.argv[1],list(map(int,sys.argv[2].split(','))))
