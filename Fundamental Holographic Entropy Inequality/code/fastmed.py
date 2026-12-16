"""Force the terminal median closure and export exact separation witnesses."""
import os,ctypes as ct,numpy as np,time
from closure import *
from treecuts import cut,witness
from screen import samples
libmed=ct.CDLL(str(Path('tmp/wmed.dll' if os.name=='nt' else 'tmp/wmed.so').resolve()))
def pt(a):return ct.c_void_p(a.ctypes.data)
def weight_table(side):
    bits=np.unpackbits(np.arange(256,dtype=np.uint8)[:,None],bitorder='little',axis=1)
    return np.pad(np.array([b for m,b in side],dtype=np.int32),(0,64-len(side))).reshape(8,8)@bits.T
def codes(x):
    return sum((1<<i) for i,b in enumerate(x) if b)
def fast(v,cap=18000,verbose=False):
    n,L,R=terms(v)
    assert max(len(L),len(R))<=64
    small=max(sum(a for _,a in S) for S in (L,R))<=64
    P=np.zeros((cap,2),np.uint64);parents=np.zeros((cap,3),np.int32)
    pn=np.array(list(dict.fromkeys((enc(x,L),enc(y,R)) if small else (codes(x),codes(y)) for x,y in zip(pins(n,L),pins(n,R)))),np.uint64)
    P[:len(pn)]=pn
    fail=np.empty(3,np.int32)
    stats=np.empty(3,np.uint64)
    t=time.monotonic()
    if small:r=libmed.close_medians(len(pn),cap,pt(P),pt(parents),pt(fail),pt(stats))
    else:
        a,b=weight_table(L),weight_table(R)
        r=libmed.weighted_medians(len(pn),cap,pt(P),pt(parents),pt(fail),pt(stats),pt(a),pt(b))
    if verbose:print('closure',r,stats.tolist(),'s',round(time.monotonic()-t,3),flush=True)
    assert r in (-2,-1,0)
    m=int(stats[0])
    pairs=list(map(tuple,P[:m].tolist()))
    tree=[None]*len(pn)+list(map(tuple,parents[len(pn):m].tolist()))
    if r==-1:
        i,j,d=fail.tolist()
        return False,(i,j,d,pairs,tree)
    return (r==0 or None),(m,pairs,tree)

def signed(v):
    rc,z=fast(v)
    if rc is not True:raise ValueError(rc)
    n,L,R=terms(v)
    assert max(sum(a for _,a in S) for S in (L,R))<=64
    X,Y=zip(*[(dec(a,L),dec(b,R)) for a,b in z[1]])
    return np.asarray(X,np.int16),np.asarray(Y,np.int16)
if __name__=='__main__':
    for name,c in samples():
        v=lv(hipvec('F7'),c[:20],c[20:])
        p=fast(v,verbose=True)
        print(name,p[0],flush=True)
        if p[0] is False:
            t,e=witness(v,p)
            print('bad tree',t,flush=True)
