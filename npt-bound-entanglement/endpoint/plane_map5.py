"""Exact local compression to a qubit plane in a five-slot transpose chart."""
from path_algebra5 import *
from math import lcm,gcd
from flint import fmpz_mat as ZMat
def col(p,slot):
    u=tuple(slot if j==p[slot] else p[slot] if j==slot else j for j in p)
    assert u[slot]==slot
    return u
def lift(p,r,c):
    D={p:1}
    for h in range(r-c,r):
        T=defaultdict(int)
        for w,u in D.items():
            if w[h]==h:T[w]+=u
            else:
                T[col(w,h)]+=u
                T[w]-=u
        D={w:u for w,u in T.items() if u}
    return D
def primitive(U):
    h=U.entries()
    den=lcm(*(int(v.q) for v in h))
    a=[int(v*den) for v in h]
    g=gcd(*a)
    return Mat(np.array([u//g for u in a],dtype=object).reshape(U.nrows(),U.ncols()).tolist()),fmpq(g,den)
@cache
def planes(d,r,c):
    A=model(d,r,c);B=model(2,r)
    D=Mat(len(A.P),len(A.P))
    for j,p in enumerate(A.P):
        for t,h in lift(p,r,c).items():D[B.P.index(t),j]=h
    H=B.M*D
    T=H*A.M.transpose()*(A.M*A.M.transpose()).inv()
    assert T*A.M==H
    # For each source matrix algebra and qubit terminal, recover a rank-one Choi form.
    out={}
    for L,w in A.w.items():
        out[L]={}
        for l,v in B.w.items():
            I=list(product(range(len(w)),range(len(v))))
            W=Mat([[T[B.ranges[l].start+a*len(v)+b,A.ranges[L].start+i*len(w)+j]*fmpq(v[a],w[i])
                     for j,b in I] for i,a in I])
            if not any(W.entries()):continue
            u=next(i for i in range(len(I)) if W[i,i])
            assert W[u,u]>0
            z=Mat([[W[i,u]] for i in range(len(I))])
            assert W*W[u,u]==z*z.transpose()
            K,h=primitive(Mat([[W[i*len(v)+a,u] for a in range(len(v))] for i in range(len(w))]))
            f=h*h/W[u,u]
            assert f>0
            out[L][l]=(K,f)
    for l,v in B.w.items():
        S=Mat(len(v),len(v))
        for L,w in A.w.items():
            if l not in out[L]:continue
            K,f=out[L][l]
            X=Mat(len(w),len(w))
            for i,h in enumerate(w):X[i,i]=h
            S+=K.transpose()*X*K*f
        assert S==Mat(np.diag(v).tolist())
    return out
def show(r=5):
    t=perf_counter()
    for c in (0,1,2):
        for d in (2,3):
            T=planes(d,r,c)
            for L,V in T.items():
                print('diagram',r,c,d,L,'size',len(model(d,r,c).w[L]),'blocks',[(l,K.nrows(),K.ncols(),K.rank(),sum(bool(v) for v in K.entries()),max(abs(int(v)) for v in K.entries()),str(f)) for l,(K,f) in V.items()],flush=True)
            print('checked',r,c,d,'nonzero',sum(len(v) for v in T.values()),'secs',round(perf_counter()-t,2),flush=True)
if __name__=='__main__':show()
