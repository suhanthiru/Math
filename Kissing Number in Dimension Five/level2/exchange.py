"""Add Gram rows discovered by the heuristic separation search.
Project to the admissible domains, round inward to dyadics, and check all minors.
This function only generates new primal supports, never an upper bound.
"""
from support import *
from separate import proj,diverse
from exact import pack
import sys,math

def dyadic(k,Y,D=2**43):
    if len(Y)==0:return Y
    Z=np.minimum(np.rint(Y*D),D//2)/D
    lo=np.linalg.eigvalsh(grams(k,Z))[:,0]
    bad=(lo<4.e-12)
    if bad.any():
        Z[bad]=np.rint((Z[bad]/(1.+8e-12-np.minimum(lo[bad],0.))[:,None])*D)/D
    return Z
def extend(xs,w,src,n=500):
    f=offsets(xs)
    out=[xs[0]];new=[w[:1]]
    for k in (2,3,4):
        X=xs[k-1];v=w[f[k-1]:f[k]]
        x=src[f'x{k}'];y=src[f'v{k}']
        keep=np.flatnonzero(y>1e-10)
        x=x[keep];y=y[keep]
        if len(x):
            ids=diverse(x,y,n,dec=4)
            Y=dyadic(k,x[ids])
            A=np.vstack([X,Y]);V=np.r_[v,np.full(len(Y),v.mean()*.001)]
            J=canonical(k,A)
            _,pos=np.unique(np.round(J,6),axis=0,return_index=True)
            I=np.r_[np.arange(len(X)),np.sort(pos[pos>=len(X)])]
            A=A[I];V=V[I]
            V*=v.sum()/V.sum()
        else:A=X;V=v
        out.append(A);new.append(V)
        print('size',k,'added',len(A)-len(X),'out of',len(x))
    return out,np.concatenate(new)
def main():
    data,out,discovered=sys.argv[1:4]
    lim=int(sys.argv[4]) if len(sys.argv)>4 else 512
    tmp=BASE/'scratch'
    xs,w=load(tmp/(data+'.npz'))
    src=np.load(tmp/(discovered+'-out.npz'))
    xs,w=extend(xs,w,src,lim)
    # Use unit dummy weights, since all that matters here is domain and angle precision.
    pack(xs,np.ones_like(w))
    print('domain check passed',len(w),'rows. Minimum initial weight',w.min())
    save(tmp/(out+'.npz'),xs,w)
if __name__=='__main__':main()
