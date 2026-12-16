"""Reproduce the positive T8 table from the normal alone.

Optional search. Requires NumPy and the shared library compiled from
hugewave.c. No search state, output table or other cached arrays are read.
The independent checker boxcheck accepts only a complete, valid witness.
Run from the top directory. See README.md for compiler commands.
"""
import argparse
import ctypes as ct
import gzip
import json
import os
from pathlib import Path
import sys
import time

import numpy as np
from encode import terms, vertices, pins
from boxcheck import data

def arrays(side,mode,expected):
    out = np.empty((expected,len(side)), np.uint8)
    for i,row in enumerate(vertices(side,mode)):
        out[i] = row
    assert i+1 == expected
    return out

def codes(Y):
    """Injective int64 hash on these particular output words, verified below."""
    r = np.random.default_rng(2112)
    h = r.integers(1,2**64-1,Y.shape[1],dtype=np.uint64)
    c = Y.astype(np.uint64) @ h
    order = c.argsort()
    seq = c[order]
    assert (seq[:-1]<seq[1:]).all()
    I,J = [],[]
    for k in range(Y.shape[1]):
        high = np.flatnonzero(Y[:,k])
        ask = c[high]-h[k]
        q = seq.searchsorted(ask).clip(0,len(seq)-1)
        ok = seq[q]==ask
        i,j = high[ok],order[q[ok]]
        check = Y[i]
        check[:,k] -= 1
        assert np.array_equal(check,Y[j])
        I.append(i.astype(np.int32))
        J.append(j.astype(np.int32))
    a,b = np.concatenate(I+J),np.concatenate(J+I)
    order = np.lexsort((b,a))
    offsets = np.cumsum(np.r_[0,np.bincount(a,minlength=len(Y))],dtype=np.int32)
    return offsets,b[order]

def edges(X,steps):
    masks = (X>0) @ (1<<np.arange(X.shape[1],dtype=np.int32))
    assert np.all(masks[1:]>masks[:-1])
    E = []
    for i,h in enumerate(steps):
        a = np.flatnonzero(X[:,i])
        b = masks[a] ^ (1<<i)
        j = masks.searchsorted(b)
        ok = masks[j]==b
        block = np.empty((int(ok.sum()),3),np.int32)
        block[:,0],block[:,1],block[:,2] = a[ok],j[ok],h
        E.append(block)
    return np.concatenate(E)

def packed(R,Y):
    out = np.zeros((len(Y),128),np.uint8)
    pos = 0
    for j,(_,b) in enumerate(R):
        out[:,pos:pos+b] = np.arange(b)<Y[:,j,None]
        pos += b
    assert pos==100
    return np.packbits(out,axis=1,bitorder='little').view(np.uint64).copy()

def pin_distances(side,X):
    r = np.asarray(pins(8,side),dtype=np.int32)
    M = 1-2*(r>0).astype(np.int32)
    value = X.astype(np.int32)@M.T + r.sum(1)
    assert value.min()>=0 and value.max()<128
    return np.ascontiguousarray(value,np.uint8)

def ptr(a):
    assert a.flags.c_contiguous
    return ct.c_void_p(a.ctypes.data)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lib',required=True,help='compiled hugewave.c library')
    ap.add_argument('--out',default='tmp/rebuilt_T8.bits.gz')
    args = ap.parse_args()
    if sys.byteorder!='little' or ct.sizeof(ct.c_int)!=4 or ct.sizeof(ct.c_void_p)!=8:
        raise RuntimeError('The search requires a 64-bit little-endian machine with 32-bit C int')
    if not __debug__:
        raise RuntimeError('Do not use python -O')
    path = Path(args.out)
    if path.exists():
        raise FileExistsError('Use a fresh output path')
    path.parent.mkdir(exist_ok=True,parents=True)
    lib = ct.CDLL(str(Path(args.lib).resolve()))
    start = time.monotonic()
    q = json.loads(Path('records/T8.json').read_text())
    n,L,R = terms(q,2)
    assert n==8 and len(L)==27 and len(R)==32
    steps = [a for _,a in L]
    X = arrays(L,'real',820608)
    E = edges(X,steps)
    assert len(E)==6863104
    print('Input geometry',X.shape,E.shape,flush=True)
    Y0 = arrays(R,'unit',263417)
    off,link = codes(Y0)
    # Even-mass labels are a search heuristic. Existence uses only the table.
    idx = np.flatnonzero(Y0.sum(1)%2==0).astype(np.int32)
    Y = Y0[idx]
    rev = np.full(len(Y0),-1,np.int32)
    rev[idx] = np.arange(len(Y))
    P = packed(R,Y)
    dx,dy = pin_distances(L,X),pin_distances(R,Y)
    K,N,M = 48,len(X),len(Y)
    stride = int(dx.max())+1
    assert M==131709
    A = np.zeros((9,stride,(M+63)//64),np.uint64)
    for j,col in enumerate(dy.T):
        for d in range(stride):
            a = np.packbits(col<=d,bitorder='little')
            A[j,d].view(np.uint8)[:len(a)] = a
    C = np.empty(N,np.int32)
    D = np.zeros((N,K),np.int32)
    assert not lib.pin_counts(N,M,K,stride,ptr(A),ptr(dx),ptr(C),ptr(D))
    print('Labels',M,'initial singles',np.count_nonzero(C==1),flush=True)
    def params(count,domain):
        return (N,M,K,stride,ptr(A),ptr(dx),ptr(dy),len(E),ptr(E),ptr(count),ptr(domain),
                ptr(P),ptr(idx),ptr(rev),len(Y0),ptr(off),ptr(link))
    stats = np.zeros(12,np.int32)
    order = C.argsort(kind='stable').astype(np.int32)
    z = np.empty(N,np.int32)
    rc = lib.force(*params(C,D),ptr(order),11,-1,313,ptr(z),None,0,ptr(stats))
    if rc:
        raise RuntimeError(f'Initial propagation exited with code {rc}')
    print('Pruned domains',int(C.sum()),np.count_nonzero(C==1),flush=True)
    seed = 935
    order = np.argsort(C+np.random.default_rng(seed).random(N)).astype(np.int32)
    c,d = C.copy(),D.copy()
    rc = lib.attempt(*params(c,d),ptr(order),20,0,seed,ptr(z),None,300,3,0,ptr(stats))
    if rc:
        raise RuntimeError(f'Search exited with code {rc}')
    print('Assignment',stats[:4].tolist(),flush=True)
    del c,d
    order = C.argsort(kind='stable').astype(np.int32)
    for mode in (1,0,1,3,0):
        out = np.empty_like(z)
        rc = lib.descend(*params(C,D),ptr(z),ptr(out),ptr(order),seed+21,mode,4500000,180,ptr(stats))
        print('Repair',rc,stats[:6].tolist(),flush=True)
        if rc<0:
            raise RuntimeError(f'Search exited with code {rc}')
        z = out
        if rc==0: break
        seed += 1911
    if rc:
        raise RuntimeError('No table found in this run. No negative conclusion follows.')
    assert (z>=0).all() and (z<M).all()
    groups = [0]*len(steps)
    meta = dict(vector=q,k=2,steps=steps,groups=groups,format='bits-le')
    with path.open('xb') as base:
        with gzip.GzipFile(filename='',mode='wb',fileobj=base,mtime=0) as f:
            f.write(json.dumps(meta).encode()+b'\n')
            f.write(P[z].view(np.uint8)[:,:13].tobytes())
    _,check = data(q,path,steps,groups,2)
    print('Verified',path,check,'seconds',round(time.monotonic()-start,2))

if __name__=='__main__':
    main()
