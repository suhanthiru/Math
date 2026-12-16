"""An integer congruence certificate for a path with ten black inner edges.

Default verification uses only the standard library. --generate repeats
the modular elimination (requires NumPy) before verifying the result.
"""
from pathlib import Path
import argparse
from itertools import product

DEST=Path('certificates/path_mod.txt')
MOD=8192
TARGET=8
N=12

def require(b,*a):
    if not b:raise ValueError(a)

def check():
    weights={}
    for row in DEST.read_text(encoding='ascii').splitlines():
        j,m,z=map(int,row.split())
        require((j,m) not in weights and 0<j<N-1 and 0<m<1<<N and m>>j&1 and 0<z<MOD)
        weights[j,m]=z
    count=0
    for start in range(3):
        for ds in product((1,2),repeat=N-1):
            w=[start]
            for t in ds:w.append((w[-1]+t)%3)
            score=0
            for j in range(1,N-1):
                m=sum(1<<i for i,a in enumerate(w) if a==w[j])
                z=weights.get((j,m),0)
                score+=z if w[j-1]==w[j+1] else -z
            require(score%MOD==TARGET,w,score)
            count+=1
    require(count==3*(1<<(N-1)))
    print('path congruence:',len(weights),'weights,',count,'words, residue',TARGET,'mod',MOD)

def generate():
    import numpy as np
    from path_rank import build
    # The rows have integral sum zero over the columns. Work with the
    # normalized words starting 0,1. At level l keep a row modulo M/2^l
    # and the coefficients for 2^l times the row modulo M.
    W,rows=build(N-2)
    keys=sorted(rows,key=lambda k:sum(x!=0 for x in rows[k]))
    K=len(keys)
    A=np.array([rows[k] for k in keys],np.int32)%MOD
    B=np.eye(K,dtype=np.int32)
    todo=list(range(K))
    r=np.ones(len(W),dtype=np.int32)
    z=np.zeros(K,dtype=np.int32)
    for l in range(4):
        m=MOD>>l
        rank=0;more=[]
        for t,i in enumerate(todo):
            hit=np.flatnonzero(A[i]&1)
            if not hit.size:
                more.append(i);continue
            j=hit[0];rank+=1
            d=pow(int(A[i,j]),-1,m)
            A[i]=A[i]*d%m
            B[i]=B[i]*d%MOD
            sub=np.array(todo[t+1:]+more,dtype=np.int32)
            sub=sub[A[sub,j]!=0]
            f=A[sub,j,None]
            A[sub]=(A[sub]-f*A[i])%m
            B[sub]=(B[sub]-f*B[i])%MOD
            if r[j]:
                z=(z+(int(r[j])<<(3-l))*B[i])%MOD
                r=(r-r[j]*A[i])%(MOD//TARGET)
        print('level',l,'extra pivots',rank,'remaining rows',len(more))
        if not np.any(r):break
        require(not np.any(A[more]&1),'expected divisibility')
        A[more]//=2
        todo=more
    require(not np.any(r),'unreduced remainder')
    out=sorted((i,u,int(v)) for (i,u),v in zip(keys,z) if v)
    DEST.write_bytes(''.join(f'{i} {u} {v}\n' for i,u,v in out).encode('ascii'))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--generate',action='store_true')
    if p.parse_args().generate:generate()
    check()
