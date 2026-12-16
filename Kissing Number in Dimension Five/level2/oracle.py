"""Numerical oracle for the missing kernel directions in a restricted search.
Precompute the largest moment, then extract smaller kernels by their labels.
"""
import sys,math,time,hashlib
import numpy as np
from support import load,BASE
from model import Kernel
from condition import equilibrate,scaled_u

def compute(data,d1,d2,file,threads=2,chunk=110):
    t0=time.monotonic()
    root=BASE/'scratch'
    p=root/(data+'.npz')
    xs,w=load(p)
    sig=hashlib.sha256(p.read_bytes()).hexdigest()
    print('source',data,sig,'N',w[0],flush=True)
    K=Kernel(d1,d2)
    v=np.zeros(K.n);v[0]=1
    for k,sl,M in K.panels(xs,threads=threads,chunk=chunk):
        v+=np.einsum('i,ij->j',w[sl],M)
        if sl.start//5000!=sl.stop//5000 or sl.stop==len(w):
            print(k,sl.stop,'of',len(w),'time',round(time.monotonic()-t0,1),flush=True)
    print('full moment computed',K.n,flush=True)
    np.savez(root/(file+'.npz'),d1=d1,d2=d2,v=v,source=data,sha256=sig)
    view(file)

def extract(K,file):
    # Order by total partition size, then the radial coordinate within each block.
    f=np.load(BASE/'scratch'/(file+'.npz'))
    d1,d2=int(f['d1']),int(f['d2'])
    if K.d1>d1 or K.d2>d2:raise ValueError('moment degree insufficient')
    z=f['v']
    out=np.zeros(K.n)
    # The Chebyshev coordinates and their scaling are independent of d1,d2.
    # No need to re-read the large zonal file when restricting a stored vector.
    pos=0;blocks={b.lam:b for b in K.blocks}
    for a in range(d1+1):
        for l in range(1+min(a,d1-a)):
            if a==l and l%2:continue
            n=len(range(l%2,a-l+1,2))*(1+(d2-a-l)//2)+int(l==0)+int(a==0)
            size=math.comb(n+1,2)
            if (a,l) in blocks:
                b=blocks[a,l]
                out[b.sl]=z[pos:pos+size][np.triu_indices(n)[1]<b.dim]
            pos+=size
    if pos!=len(z):raise ValueError('wrong vector length')
    return out

def view(file):
    f=np.load(BASE/'scratch'/(file+'.npz'))
    d1,d2=int(f['d1']),int(f['d2'])
    K=Kernel(d1,d2)
    xs,w=load(BASE/'scratch'/(str(f['source'])+'.npz'))
    L=equilibrate(K,xs,w)
    raw=f['v']
    if not np.array_equal(extract(K,file),raw):raise ValueError('block map')
    v=scaled_u(K,L,raw)
    for i in range(min(14,d1),d1+1,2):
        for j in range(max(i,min(18,d2)),d2+1,2):
            bad=[]
            for b in K.blocks:
                if sum(b.lam)>i:continue
                n=sum(t<2 or 2*r+sum(b.lam)<=j for t,r,s in b.basis)
                q=np.linalg.eigvalsh(b.mat(v)[:n,:n])
                bad.extend((x,b.lam) for x in q)
            print(i,j,'minimum',min(bad)[1],round(float(min(bad)[0]),9),'negative counts',
                  [sum(1 for x,_ in bad if x<-tol) for tol in (1.e-7,.001,.01,.1)],flush=True)
if __name__=='__main__':
    if sys.argv[1]=='view':view(sys.argv[2])
    else:compute(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],*map(int,sys.argv[5:]))
