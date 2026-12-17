"""Find a small dual obstruction for *replacing* the fixed degree-9 cut
on a frozen Tomar kernel by a lower-degree edge polynomial.
Numerical discovery. See degreeexact.py for the rational certificate.
"""
from impact import coefficients,scores,BASE
import itertools as it
import numpy as np
import sys,json
from pathlib import Path
from scipy.optimize import linprog

def points(k,D):
    E=list(it.combinations(range(k),2))
    def ix(a,b):return E.index(tuple(sorted((a,b))))
    orders=np.array([[ix(p[i],p[j]) for i,j in E] for p in it.permutations(range(k))])
    # Make the first edge least, and break its stabilizer.
    out=[]
    v=np.arange(-D,D//2+1)
    for x in v:
        V=v[v>=x]
        y=np.indices([len(V)]*(len(E)-1),dtype=np.int32).reshape(len(E)-1,-1).T
        X=np.column_stack((np.full(len(y),x),V[y]))
        for p in orders[1:]:
            neq=X!=X[:,p]
            h=neq.argmax(axis=1)
            inds=np.arange(len(h))
            X=X[X[inds,h]<=X[inds,p[h]]]
        G=np.tile(D*np.eye(k),(len(X),1,1))
        for e,(i,j) in enumerate(E):G[:,i,j]=G[:,j,i]=X[:,e]
        out.append(X[np.linalg.eigvalsh(G)[:,0]>-1.e-9])
    return np.vstack(out)/D
def terms(X,k,d):
    E=list(it.combinations(range(k),2))
    def u(i,j):return X[:,E.index(tuple(sorted((i,j))))]
    result=np.zeros((len(X),d+1))
    for i,j in E:
        rem=[u(i,z)-u(j,z) for z in range(k) if z not in (i,j)]
        coef=(k-2)*rem[0]*rem[-1]
        result+=coef[:,None]*np.polynomial.chebyshev.chebvander((4*u(i,j)+1)/3,d)
    return result
def minimax(Xs,Ys,d,nonnegative):
    grid=np.linspace(-1,.5,385) if nonnegative else np.zeros(0)
    B=np.vstack([terms(X,k,d) for k,X in zip((3,4),Xs)])
    T=-np.polynomial.chebyshev.chebvander((4*grid+1.)/3,d) if len(grid) else np.zeros((0,d+1))
    A=np.column_stack((np.vstack([B,T]),-np.r_[np.ones(len(B)),np.zeros(len(T))]))
    rhs=-np.r_[*Ys,np.zeros(len(T))]*1.e6
    c=np.eye(1,d+2,d+1)[0]
    s=linprog(c,A_ub=A,b_ub=rhs,bounds=(None,None),method='highs-ds',
        options=dict(primal_feasibility_tolerance=1.e-9,dual_feasibility_tolerance=1.e-9))
    if s.x is None:print('no solution',s.message);return None
    w=-s.ineqlin.marginals
    print('d',d,'positive required',nonnegative,'min max',s.fun,'coeff',np.round(s.x[:-1],8),'active',sum(w>0),flush=True)
    support=[]
    for p in np.flatnonzero(w>0):
        a=p
        for X in Xs:
            if p<len(X):
                R=X[p].tolist()
                break
            p-=len(X)
        else:R=[float(grid[p])]
        support.append(R)
        if s.fun>0:print(R,w[a],-rhs[a],flush=True)
    return s.fun,s.x[:-1],support

def run(path,d=6,D=4,more=False):
    kernel,eta=coefficients(path)
    X=[points(k,D) for k in (3,4)]
    if more:
        add=np.load(BASE/'certificates'/'fg1420.npz')['x4']
        Q=np.unique(np.vstack([np.sort(add[:,i],axis=1) for i in ([0,1,3],[0,2,4],[1,2,5],[3,4,5])]),axis=0)
        X[1]=np.vstack([X[1],add]);X[0]=np.vstack([X[0],Q])
    Y=[]
    for k,x in zip((3,4),X):
        print('evaluating',k,len(x),flush=True)
        y=scores(kernel,k,x,2)
        print('max',max(y),'positive',sum(y>0),flush=True)
        Y.append(y)
    name=BASE/'scratch'/(Path(path).name.split('.')[0]+'-cut')
    np.savez(name,x3=X[0],x4=X[1],y3=Y[0],y4=Y[1])
    for j in range(d,-1,-1):
        out=minimax(X,Y,j,True)
        if out and out[0]>1.e-7:
            second=minimax(X,Y,j,False)
            if second and second[0]>1.e-7:out=second
            name.with_suffix('.json').write_text(json.dumps(dict(deg=j,data=out[-1])),encoding='ascii')
            break
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
