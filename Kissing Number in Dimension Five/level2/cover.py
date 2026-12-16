"""Strictly positive test rows for all root-angle slices of the edge square.

For t in [-1,1/2], use G12=t, G13=G14=G34=1/2,
G23=G24=b. If t<=1/4 put b=-1/2. Otherwise use -1/4.
Each complementary product is nonnegative. The t edge has value
(1/2-b)^2>0. The projection of either last point to the first plane
has squared norm (1/4+b^2-bt)/(1-t^2)<=2/3 with the antipodal point
handled by continuity. The two residuals can therefore have the
necessary inner product 1/2 minus that norm.
"""
import sys
from grid import grid
from support import BASE,load,save,coalesce
from exact import pack
import numpy as np

def positive(t):
    t=np.asarray(t)
    a=np.full_like(t,.5)
    b=np.where(t<=.25,-.5,-.25)
    X=np.stack([t,a,a,b,b,a],1)
    return X

def main(src,name,D,weight=.004):
    xs,w=grid(*load(BASE/'scratch'/(src+'.npz')),D,True)
    a=np.arange(-D,D//2+1)/D
    X=positive(a)
    xs[-1]=np.vstack([xs[-1],X])
    w=np.r_[w,np.full(len(X),weight)]
    out,w=coalesce(xs,w,dec=10)
    # A grid may be prepared from a calibration list with zero weights.
    w=np.maximum(w,1.e-5)
    pack(out,w)
    print('full grid',D,'positive rows',len(X),'sizes',list(map(len,out)))
    save(BASE/'scratch'/(name+'.npz'),out,w)
if __name__=='__main__':main(sys.argv[1],sys.argv[2],int(sys.argv[3]))
