"""Diagnostics only. Uses floating point. Any floor must pass the independent checker."""
from support import *
from multiplier import append_blocks
from model import Kernel
import sys
from scipy.linalg import eigvalsh
def inspect(name,d1,d2,data='small'):
    tmp=BASE/'scratch'
    xs,w=load(tmp/(data+'.npz'))
    state=np.load(tmp/(name+'-state.npz'))
    x=state['x']; p=state['p']; y=state['y'];s=state['s']
    print('k',int(state['k']),'N',x[0],'goal',y[0],'range weights',x.min(),x.max(),'gap',p@y+x@s)
    K=Kernel(d1,d2)
    q=offsets(xs)
    for k,X in enumerate(xs,1):
        v=x[q[k-1]:q[k]]
        print(k,len(v),'mass',v.sum(),'cut',v@local(k,X),'TV change',sum(abs(v-w[q[k-1]:q[k]]))/v.sum())
    for d in [7,9,11,13,15,17,19]:
        A,blocks,meta=append_blocks(K,xs,w,d)
        radii=[]
        for b in blocks:
            X=np.r_[np.zeros(K.n),x@A]
            Q=np.r_[np.zeros(K.n),x[q[2]:q[3]]@A[q[2]:q[3]]]
            radii.append(eigvalsh(b.mat(X),b.mat(Q))[0])
        cost=max(0.,-min(radii))
        print('d',d,'generalized minima',*(round(r,7) for r in radii),'thinning N~',round(x[0]/(1+cost),5))
    print('min p, y, eigen counts')
    for v in [p,y]:
        eig=np.concatenate([eigvalsh(b.mat(v)) for b in K.blocks])
        print(np.percentile(eig,[0,.1,1,10,50,90,99,100]))
if __name__=='__main__':inspect(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),*sys.argv[4:])
