from conditional import *
from atoms import cuts
from multiplier import function,extract
from differential import simple

def check(d1,d2):
    rng=np.random.default_rng(5135)
    K=Kernel(d1,d2)
    R=restricted(K)
    xs,w=load(BASE/'scratch/k1420-best.npz')
    ids=rng.choice(len(xs[3]),11,replace=False)
    X=xs[3][ids]
    for N in (5,43):
        A=reduced_groups(R,N)
        M=A.rows(4,X)
        v=np.ones(len(X))*math.comb(N,4)/len(X)
        Z,B,t=induced_edges(X,N,7,R.n,v)
        Y=rng.normal(size=R.n+Z.shape[1])
        for b in B:
            U=b.mat(Y)
            Y[b.sl]=b.vec(U@U.T)
        h=function(extract(Y,B,t))
        for i in range(len(X)):
            a,b=project(X[i:i+1],v[i:i+1],N,merge=False)
            s=np.zeros(R.n)
            for k,sl,H in R.panels(a,1,10):s+=b[sl]@H
            s=s/math.comb(N,4)
            err=abs(M[i]-s).max()
            if err>1.e-8:raise ValueError(('mismatch',i,err))
            q=cuts(a,h)@b/math.comb(N,4)
            if not np.isclose(Z[i]@Y[R.n:],q,atol=1e-11):raise ValueError('edge mismatch')
        print('projection check passed',d1,d2,N)
if __name__=='__main__':check(6,8);check(14,20)
