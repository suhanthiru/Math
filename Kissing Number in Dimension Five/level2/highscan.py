"""Inspect or certify just the extra angular blocks on an existing table.

Use exact.py separately through low-1 at the same or a larger radial
degree. The trivial block is repeated at every stage.
"""
import time,sys
import numpy as np
import exact
from model import Kernel

def run(src,d1,d2,mode='scan',low=19,threads=2):
    start=time.monotonic()
    xs,w=exact.load(src)
    print(src,'masses',len(w),'N',w[0],flush=True)
    if mode=='check':
        packed,bb,mass=exact.pack(xs,w)
        exact.check_mul(exact.native())
    elif mode!='scan':raise ValueError(mode)
    for d in range(low,d1+1):
        print('angular degree',d,'radial bound',d2,'elapsed',round(time.monotonic()-start,1),flush=True)
        if mode=='scan':
            K=Kernel(d,d2,low=d)
            v=K.moment(xs,w,threads)
            eig=[]
            for b in K.blocks[1:]:
                G=b.mat(v);s=1/np.sqrt(np.maximum(abs(G.diagonal()),1.e-27))
                z=np.linalg.eigvalsh(s[:,None]*G*s)
                eig.append((z[0],b.lam,int((z<0).sum()),G.diagonal().min()))
            print('numerical eigenvalues',d,'negative',sum(t[2] for t in eig),
                  'least',[(tuple(t[1]),round(float(t[0]),6),t[2]) for t in sorted(eig)[:4]],flush=True)
            del K
        else:
            T=exact.Table(d,d2,low=d)
            cols=T.evaluate(xs,packed,threads)
            T.test(cols,len(w),mass)
            print('PASS additional blocks',d,len(T.blocks)-1,flush=True)
            del T
    print('elapsed',round(time.monotonic()-start,2))
if __name__=='__main__':
    p,a,b,m,*extra=sys.argv[1:]
    run(p,int(a),int(b),m,*map(int,extra))
