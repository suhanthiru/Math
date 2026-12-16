"""Certify projected and unprojected rooted positivity at fixed cardinality.

Proof uses integer Q119 with a rigorous absolute error, then fraction-free
elimination of a symmetric lower bound. Run audit_aux.py for a second,
rational implementation comparing individual entries on a small test set.
"""
from exact import BASE, aligned, bareiss, check_mul, pack, demand, ONE, SHIFT
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
import hashlib,itertools as it, math, sys, time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np

def describe(projected=9,harmonic=9):
    demand(0<=projected<=12 and 0<=harmonic<=12,'limit')
    specs=[];fs=[];col=0
    for full,total in enumerate((projected,harmonic)):
        if not total:continue
        for k in range(1 if full else 0,(total if full else total//3)+1):
            d=total-(k if full else 3*k)
            for mode in ((1,2) if d%2 else (0,3)):
                r=(d-mode.bit_count())//2
                if r<0:continue
                for s in (1,-1):
                    # Separate t^i offsets on the roots only for harmonics in R^5.
                    # In the scalar projected block the cardinality identity
                    # expresses them as sums with constant f(u,v).
                    basis=[(i,-1,-1) for i in range(r+1)] if full else []
                    offset=len(basis)
                    basis.extend((i,j,l) for i in range(r+1) for j in range(r+1-i)
                                 for l in range(min(j,r-i-j)+1) if j!=l or s==1)
                    m=len(basis)
                    if not m:continue
                    specs.append((full,k,mode,s,offset,m,len(fs),col))
                    fs.extend(basis)
                    col+=math.comb(m+1,2)
    demand(col>0,'empty verification')
    return np.array(specs,np.int32),np.array(fs,np.int32),col

def prepare(X,w,N):
    demand(5<=N<=64 and int(N)==N and w.ndim==1 and X.shape==(len(w),6),'input')
    payload,_,mass=pack([np.empty((1,0)),np.empty((0,1)),np.empty((0,3)),X],
                        np.concatenate((np.zeros(1),w)))
    demand(0<mass<1<<18,'weight sum')
    return payload[112:]

def evaluate(packed,N,specs,fs,nc,nt=3):
    lib=c.CDLL(str(BASE/'scratch'/'auxiliary.dll'))
    lib.auxiliary.argtypes=[c.c_size_t]*5+[c.c_void_p]*4
    lib.auxiliary.restype=None
    lib.checkmul.argtypes=[c.c_size_t]+[c.c_void_p]*3
    lib.checkmul.restype=None
    check_mul(lib)
    demand(nt>=1 and len(packed)%112==0,'packed data')
    def chunk(data):
        u=aligned(16*nc)
        lib.auxiliary(len(data)//112,N,len(specs),nc,len(fs),aligned(data),
                      specs.ctypes.data,fs.ctypes.data,u)
        v=u.raw
        return [int.from_bytes(v[i:i+16],'little',signed=True) for i in range(0,len(v),16)]
    m=len(packed)//112
    step=112*max(64,math.ceil(m/(nt*4)))
    V=[0]*nc
    with ThreadPoolExecutor(nt) as pool:
        for part in pool.map(chunk,(packed[i:i+step] for i in range(0,len(packed),step))):
            V=list(map(int.__add__,V,part))
    return V

def certify(v,specs,m):
    # See note for error bound. Each site contributes six edge terms.
    E=6*m*(1<<36)
    vals=[]
    for ix,spec in enumerate(specs):
        full,k,mode,s,offset,n,_,pos=map(int,spec)
        T=[[0]*n for i in range(n)]
        for i,j in it.combinations_with_replacement(range(n),2):
            T[i][j]=T[j][i]=v[pos]-int(i==j)*n*E
            pos+=1
        ok,index,d,piv=bareiss(T)
        key=('harmonic' if full else 'projected',k,mode,s,n)
        demand(ok,('unproved',key,index))
        ratio=min(piv)/E
        vals.append((ratio,key))
        print(*key,'pivot/error',float(ratio))
    print('PASS blocks',len(vals),'min pivot/error',float(min(vals)[0]),min(vals)[1])
def run(file,projected=9,harmonic=9,nt=3):
    t=time.monotonic()
    print('archive sha256',hashlib.sha256(Path(file).read_bytes()).hexdigest())
    with np.load(file,allow_pickle=False) as F:
        X=F['x4'];w=F['w'];N=F['N'].item()
    packed=prepare(X,w,N)
    specs,fs,nc=describe(projected,harmonic)
    print('sites',len(w),'N',N,'degrees',projected,harmonic,'entries',nc,'blocks',len(specs),flush=True)
    v=evaluate(packed,int(N),specs,fs,nc,nt)
    certify(v,specs,len(w))
    print('elapsed',round(time.monotonic()-t,2))
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
