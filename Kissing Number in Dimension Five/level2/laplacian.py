"""Search for signed edge tests at prescribed size via graph Laplacians.
For p(t) let f_x=sum_{z != x} p(t_xz). If graph H has degree at most D,
 n * sum_H (f_x-f_y)^2 <= 2 D * sum_all (f_x-f_y)^2.
No centering terms of degree five or six need explicit moment variables.
Use only dyadic grid tables and keep collision-free angle bins.
"""
import numpy as np
from numpy.polynomial.chebyshev import chebvander
import json,sys,itertools
from pathlib import Path
import scipy.linalg as la

E=list(itertools.combinations(range(4),2))
def ix(i,j):return E.index(tuple(sorted((i,j))))
THRESHOLDS={'lower':[(182,5),(199,4),(203,3),(210,2),(222,1)],
            'upper':[(117,16),(122,15),(127,14)]}
def indicators(s,a,name):
    if name=='upper':return s>={117:.46,122:.48,127:999/2000}[a]
    return s<=-a/256.
def tab(d,extra):
    t=np.arange(-128,65)/128.
    v=chebvander((4*t+1)/3,d)[:,1:]
    for a in extra:v=np.column_stack((v,t>=a/128))
    return v
def matrices(X,w,N,d,extra):
    T=tab(d,extra)
    k=T.shape[1]
    W=np.zeros((193,k,k))
    for i,j in E:
        a,b=sorted(set(range(4))-{i,j})
        m=X[:,ix(i,j)]
        order=np.argsort(m)
        P=T[X[order,ix(i,a)]]-T[X[order,ix(j,a)]]
        Q=T[X[order,ix(i,b)]]-T[X[order,ix(j,b)]]
        g=w[order]
        edges=np.r_[0,np.bincount(m,minlength=193).cumsum()]
        for h in range(193):
            r=slice(edges[h],edges[h+1])
            A=P[r]+Q[r];B=P[r]-Q[r]
            W[h]+=((A.T*g[r])@A*(N-2)-(B.T*g[r])@B*(N-4))*.5
    return (W+W.transpose(0,2,1))*.5
def settings():
    t=np.arange(-128,65)/128.
    for name,L in THRESHOLDS.items():
        for a,D in L:
            yield name+str(a),D,indicators(t,a,name)
def numerical(path,d,extra,save):
    Z=np.load(path)
    X=Z['x4'];w=Z['w']/Z['w'].sum()
    n=int(Z['N']);assert n==43
    I=(128*X+128).astype(int)
    assert np.all(I==128*X+128)
    W=matrices(I,w,n,d,extra)
    S=W.sum(axis=0)
    print(path,'n',n,'degree',d,extra,'mass',S[0,0],'min all',la.eigvalsh(S)[0],flush=True)
    T=tab(d,extra)
    found=[]
    for tag,D,r in settings():
        A=W[r].sum(axis=0)
        M=2*D*S-n*A
        v,U=la.eigh(M)
        print(tag,'minimum signed',v[0],'raw',la.eigvalsh(A)[0],'p=t',M[0,0],'negative',sum(v<0),flush=True)
        if v[0]<-1.e-8:
            a=T@U[:,0]
            for b in (1,2,4,8,16,64,256,1024,65536,2**20):
                B=np.rint(a*b/np.max(abs(a))).astype(int)
                L=np.unique(B)
                t=0
                for i,j in E:
                    z,q=sorted(set(range(4))-{i,j})
                    c=B[I[:,ix(i,z)]]-B[I[:,ix(j,z)]]
                    e=B[I[:,ix(i,q)]]-B[I[:,ix(j,q)]]
                    t+=w@((2*D-n*r[I[:,ix(i,j)]])*(c*c+e*e+2*(n-3)*c*e))
                if t<0:
                    print('integer step function',b,'values',len(L),t,flush=True)
                    found.append(dict(tag=tag,values=B.tolist()))
                    break
    if save:Path(save).write_text(json.dumps(found,separators=(',',':')),encoding='ascii')
if __name__=='__main__':
    path,d,*r=sys.argv[1:]
    extra=[] if not r or not r[0] else list(map(int,r[0].split(',')))
    numerical(path,int(d),extra,r[1] if len(r)>1 else '')
