#!/usr/bin/env python3
"""Independent, non-native reviewer for a triples.py receipt or candidate.

Checks primitive labels against pins, rebuilds canonical pair repairs by
simple Python loops and covers each exceptional third word with a direct
finite assignment search. Use --oa --all for the full interval control.
This script does not load the compiled library or call its algorithm.
"""
import argparse
from array import array
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import hashlib, json, math, struct, sys
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from verify_t8 import L,R,PARTIES,pin,check
EXPECTED='c4917d80e211557757064644fe319977a4513b0e913f9c1d4e18a015389a8fc6'
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,default=Path('tmp/T8.triples'))
    ap.add_argument('--dir',type=Path,default=Path('tmp/shards'))
    ap.add_argument('--oa',action='store_true')
    ap.add_argument('--all',action='store_true')
    ap.add_argument('--receipt',type=Path)
    ap.add_argument('--failure',type=Path)
    ap.add_argument('--limit',type=int,default=3)
    a=ap.parse_args()
    check(sys.byteorder=='little','little endian')
    check(hashlib.sha256(a.input.read_bytes()).hexdigest()==EXPECTED,'input digest')
    def get(g,k):
        v=array('Q');v.fromfile(g,k);return v
    with a.input.open('rb') as g:
        check(g.read(32)==struct.pack('<8sQQQ',b'T8TRP1\0\0',820608,10435,9),'header')
        X=get(g,820608);Y=get(g,10435);px=get(g,9);py=get(g,9)
        G=get(g,2*len(X))
    check(list(px)==[pin(L,t,1) for t in PARTIES] and
          list(py)==[pin(R,t,1) for t in PARTIES],'pins')
    if a.oa:
        indices=[i for i,x in enumerate(X) if x|px[0]==px[0]]
        X=[X[i] for i in indices];Y=[y for y in Y if y|py[0]==py[0]]
        G=[G[2*i+k] for i in indices for k in (0,1)]
        check((len(X),len(Y))==(648,162),'O-A shapes')
    n=len(X)
    check(max(X)<2**38 and max(Y)<2**50 and len(set(Y))==len(Y),'mask ranges')
    d=int.bit_count
    @lru_cache(maxsize=1024)
    def labels(i):
        costs=[d(X[i]^p) for p in px]
        return tuple(u for u,y in enumerate(Y) if all(d(y^b)<=c for b,c in zip(py,costs)))
    def solve(ids,known=None):
        if known is None:known={}
        if not ids:return True
        x=min(ids,key=lambda i:len(labels(i)))
        for u in labels(x):
            if all(d(Y[u]^Y[v])<=d(X[x]^X[j]) for j,v in known.items()):
                if solve([j for j in ids if j!=x],dict(list(known.items())+[(x,u)])):return True
        return False
    def metadata(receipt):
        check(receipt['meta']['data']==EXPECTED and receipt['meta']['interval']==a.oa and
              receipt['meta']['words']==n,'receipt domain')
    if a.failure:
        rec=json.loads(a.failure.read_text());metadata(rec)
        case=rec['failure']
        check(case['code'] in (2,3),'not a geometric failure')
        ids=case['indices'][:case['code']]
        check(len(set(ids))==len(ids) and all(0<=i<n for i in ids),'failed word IDs')
        check([X[i] for i in ids]==case['masks'],'failed masks')
        check(not solve(ids),'counterexample did not reproduce')
        print('No assignment in folded right box on',ids,'masks',case['masks'])
        return
    pref=array('H')
    pref.frombytes((a.dir/'preferred.bin').read_bytes())
    check(len(pref)==n and max(pref)<len(Y),'preferred index range')
    b=[Y[u] for u in pref]
    for p,q in zip(px,py):
        check(all(d(x^p)>=d(y^q) for x,y in zip(X,b)),'preferred label violates a pin')
    print('All',n,'preferred labels verified at the nine pins.',flush=True)
    doubles=[sum(3<<(2*k) for k in range(50) if y>>k&1) for y in Y]
    @lru_cache(maxsize=1024)
    def short(i):
        g=G[2*i]+(G[2*i+1]<<64)
        t=sorted(labels(i),key=lambda v:(d(g^doubles[v]),v))[:8]
        check(t[0]==pref[i],'preferred ordering')
        return t
    def pick(i,j):
        if i>j:
            u,v=pick(j,i);return v,u
        radius=d(X[i]^X[j])
        def ok(u,v):return d(Y[u]^Y[v])<=radius
        f,h=short(i),short(j)
        for k in range(1,8):
            if k<len(f) and ok(f[k],h[0]):return f[k],h[0]
            if k<len(h) and ok(f[0],h[k]):return f[0],h[k]
        for u in labels(i):
            if ok(u,h[0]):return u,h[0]
        for v in labels(j):
            if ok(f[0],v):return f[0],v
        for u in labels(i):
            for v in labels(j):
                if ok(u,v):return u,v
        raise ValueError('unrepairable pair')
    def review(i):
        repairs=defaultdict(list)
        for j in range(n):
            if d(X[i]^X[j])<d(b[i]^b[j]):
                u,v=pick(i,j)
                check(u in labels(i) and v in labels(j) and d(Y[u]^Y[v])<=d(X[i]^X[j]),'pair repair')
                repairs[u].append((j,v))
        failed=exceptional=0
        for u,entries in repairs.items():
            for z in range(n):
                if i==z or d(X[i]^X[z])>=d(Y[u]^b[z]):continue
                failed+=1
                for j,v in entries:
                    if z==j:continue
                    exceptional+=1
                    ok=any(d(Y[r]^Y[u])<=d(X[z]^X[i]) and d(Y[r]^Y[v])<=d(X[z]^X[j])
                           for r in labels(z))
                    check(ok or solve([i,j,z]),'no triple witness in reference search')
        return [1,n-1,sum(map(len,repairs.values())),len(repairs),failed,exceptional]
    if a.all:
        check(a.oa,'use sampled receipts for the global domain')
        rows=list(range(n))
        expected=[]
        if a.receipt:
            r=json.loads(a.receipt.read_text());metadata(r)
            check(r['meta']['shards']==1 and r['done']==n and 'failure' not in r,'complete control')
            expected=r['sum'][:6]
    else:
        check(a.receipt is not None and a.limit>0,'choose --receipt or --oa --all')
        r=json.loads(a.receipt.read_text());metadata(r)
        selection=sorted(r['samples'],key=lambda item:(not item[1][5],item[1][5],item[0]))[:a.limit]
        check(selection,'no sampled rows')
        rows=[k for k,t in selection]
        expected=[sum(t[i] for k,t in selection) for i in range(6)]
    totals=[0]*6
    for i in rows:
        rec=review(i)
        if not a.all:print(i,rec,flush=True)
        totals=[u+v for u,v in zip(totals,rec)]
    if expected:check(totals==expected,'coverage count mismatch')
    print('Independently rechecked',len(rows),'rows. Coverage counters',totals)
if __name__=='__main__':main()
