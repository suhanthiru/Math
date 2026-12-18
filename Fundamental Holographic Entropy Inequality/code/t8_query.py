#!/usr/bin/env python3
"""Query the certified T8 map or either of its full-cube extensions.

Left supports use the order of verify_t8.py, with the first at the low bit.
Returned counts can be read as blocks of prefix ones and remaining zeros.
Run verify_t8.py separately to verify the full positive certificate.
"""
import argparse
import gzip
import json
import sys
from bisect import bisect_left
from math import lcm
from pathlib import Path

sys.path[:0]=[str(Path(__file__).resolve().parent.parent),str(Path(__file__).resolve().parent)]
from verify_t8 import L, R, Q, ROOT, PARTIES, PINS, enumerate_words, check, pin
import block_lift

A=tuple(a for _,a in L)
DEN=lcm(*A)
REGIONS=[set(s) for s,_ in L]
PAIRS=[(i,j,u<v) for j,v in enumerate(REGIONS) for i,u in enumerate(REGIONS[:j])
       if u.isdisjoint(v) or u<v]

def fold(counts):
    """Retract the full primitive count grid onto the compatible unit box."""
    v=list(counts)
    check(len(v)==len(A) and all(type(c) is int and 0<=c<=w
          for c,w in zip(v,A,strict=True)),'left counts')
    while True:
        changed=False
        for i,j,nested in PAIRS:
            take=min(v[i],A[j]-v[j] if nested else v[j])
            if take:
                v[i]-=take
                v[j]+=take if nested else -take
                changed=True
        if not changed:
            return tuple(v)

def expand(mask,unit):
    """Counts for a raw 38-bit unit input or a 27-bit merged input."""
    check(type(mask) is int and 0<=mask<1<<(sum(A) if unit else len(A)),'mask range')
    if not unit:
        return tuple(a*((mask>>i)&1) for i,a in enumerate(A))
    v=[]
    for a in A:
        v.append((mask&((1<<a)-1)).bit_count())
        mask >>= a
    return tuple(v)

def thresholds(v):
    """Each coordinate is active on DEN * v[i] / A[i] common levels."""
    levels=[x*(DEN//a) for x,a in zip(v,A,strict=True)]
    return tuple(sum(1<<i for i,z in enumerate(levels) if z>=j)
                 for j in range(1,DEN+1))

class Map:
    def __init__(self):
        self.blocks = {}
        self.keys=enumerate_words()
        with gzip.open(ROOT/'T8.bits.gz','rb') as f:
            meta=json.loads(f.readline())
            self.bits=f.read()
        check(meta==dict(vector=Q,k=2,steps=[2*w for w in A],
                         groups=[0]*len(A),format='bits-le'),'header')
        check(len(self.keys)==820608 and len(self.bits)==13*len(self.keys),'length')

    def doubled(self,mask):
        i=bisect_left(self.keys,mask)
        check(i<len(self.keys) and self.keys[i]==mask,'input is not realizable')
        y=int.from_bytes(self.bits[i*13:(i+1)*13],'little')
        ans=[]
        for _,b in R:
            ans.append((y&((1<<(2*b))-1)).bit_count())
            y>>=2*b
        check(not y,'unused high bits')
        return tuple(ans)

    def full(self,counts):
        """Counts for fixed primitive inputs at multiplier 2*DEN."""
        samples=[self.doubled(x) for x in thresholds(fold(counts))]
        return tuple(map(sum,zip(*samples,strict=True)))

    def merged(self,mask,copies=4):
        """Counts for fixed merged inputs at multiplier twice the copy count."""
        if copies == 6:
            return self.full(expand(mask,False))
        check(copies in (4,7,9),'copy count')
        if copies not in self.blocks:
            self.blocks[copies] = block_lift.load(copies)
        masks = block_lift.apply(self.blocks[copies],mask,copies)
        return tuple(map(sum,zip(*(self.doubled(x) for x in masks),strict=True)))

    def test(self):
        check(DEN==6,'denominator')
        for t,p in zip(PARTIES,PINS,strict=True):
            target=tuple(2*a*int(t in s) for s,a in R)
            check(self.doubled(p)==target,'doubled pin')
            v=expand(pin(L,t,1),True)
            check(v==expand(p,False) and fold(v)==v,'input pin')
            check(self.full(v)==tuple(DEN*r for r in target),'full pin')
            for copies in (4,6,7,9):
                check(self.merged(p,copies)==tuple(copies*r for r in target),'merged pin')
        # Each threshold is the common cut of all normalized coordinates.
        # Verify the scalar distance identity for every legal pair of levels.
        for a in sorted(set(A)):
            for x in range(a+1):
                for y in range(a+1):
                    result=sum(a*abs(int(j*a<=DEN*x)-int(j*a<=DEN*y))
                               for j in range(1,DEN+1))
                    check(result==DEN*abs(x-y),'threshold identity')
        from random import Random
        rng=Random(9081)
        for i in range(1000):
            x=rng.getrandbits(sum(A))
            y=x^(1<<rng.randrange(sum(A))) if i<500 else rng.getrandbits(sum(A))
            a,b=expand(x,True),expand(y,True)
            def d(u,v):
                return sum(abs(k-l) for k,l in zip(u,v,strict=True))
            check(d(fold(a),fold(b))<=d(a,b)<=(x^y).bit_count(),'fold test')
            check(d(self.full(a),self.full(b))<=2*DEN*(x^y).bit_count(),'query test')
        for i in range(1000):
            x=rng.getrandbits(len(A))
            y=x^(1<<rng.randrange(len(A))) if i<500 else rng.getrandbits(len(A))
            copies=(4,7,9)[i%3]
            check(d(self.merged(x,copies),self.merged(y,copies))<=
                  2*copies*block_lift.weight(x^y),'merged query')
        print('Pins, all scalar thresholds and 1,000 pairs on each full cube passed.')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--domain',choices=['real','merged','unit'],default='real',
                    help='real uses 27-bit realizable inputs at two. '
                         'merged uses 27-bit full inputs at eight by default. '
                         'unit uses 38-bit full inputs at twelve.')
    ap.add_argument('--copies',type=int,choices=(4,6,7,9),
                    help='merged domain only, multiplier twice this number (default 4)')
    src=ap.add_mutually_exclusive_group(required=True)
    src.add_argument('--mask',type=lambda x:int(x,0),help='integer mask, decimal, 0x or 0b')
    src.add_argument('--active',nargs='*',metavar='SUPPORT',help='activate each named input block in full')
    src.add_argument('--pin',choices=list(PARTIES))
    src.add_argument('--test',action='store_true')
    args=ap.parse_args()
    if args.copies is not None and args.domain!='merged':
        ap.error('--copies requires --domain merged')
    g=Map()
    if args.test:
        g.test()
        return
    unit=args.domain=='unit'
    if args.pin:
        x=pin(L,args.pin,int(unit))
    elif args.active is not None:
        check(len(args.active)==len(set(args.active)) and set(args.active)<=dict(L).keys(),
              'unknown or repeated support')
        x=start=0
        for s,w in L:
            b=w if unit else 1
            if s in args.active:
                x|=((1<<b)-1)<<start
            start+=b
    else:
        x=args.mask
    counts=expand(x,unit)
    if args.domain=='real':
        y=g.doubled(x)
        k=2
    elif args.domain=='merged':
        copies=args.copies or 4
        y=g.merged(x,copies)
        k=2*copies
    else:
        y=g.full(counts)
        k=2*DEN
    print(json.dumps(dict(domain=args.domain,mask=x,multiplier=k,
                          counts={s:c for (s,_),c in zip(R,y,strict=True)})))

if __name__=='__main__':
    main()
