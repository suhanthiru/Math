"""A one-point parity obstruction search using a tight star and F_2."""
from starfibre import *
def go(tag,steps=12,timeout=5):
    w6=[1]*6+[2]
    v=hipvec('U6')
    print('control',parity_witness(v,w6),flush=True)
    F=Finder(tag)
    n=7;T=[0,1,2]
    G=symmetric(7,[[0,1,2],[3,4,5]])
    swap=generated(7,[[[0,3],[1,4],[2,5]]])
    both=generated(7,[[[6,7]]])
    cyclic=generated(7,[[[0,1,2]],[[3,4,5]]])
    for h in [0,1,2,3]:
        w=[1]*6+[h,2 if h%2==0 else h]
        for k,g in enumerate(([G+swap,G,cyclic+swap] if h==0 else [G+both,G,cyclic+both,G+swap+both])):
            F.run(w,T,g,'w%d_%d'%(h,k),steps,integer=1,timeout=timeout,flip=1)
    for h in range(2):
        w=[1]*6+[h,2-h]
        for m,p in enumerate(([0,1,3,4],[3,4,5,6])):
            if sum(w[i] for i in p)!=4:continue
            g=symmetric(n,[[0,1],[3,4]])+swap
            if m==1 and h==1:g=G
            F.run(w,T,g,f'wt{h}{m}',steps,force=masks(n).index(sum(1<<i for i in p)),flip=1)
if __name__=='__main__':go(sys.argv[1],*map(int,sys.argv[2:]))
