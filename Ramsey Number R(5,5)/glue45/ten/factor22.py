"""Produce local non-square certificates using exact fraction-free determinants."""
from inspect22 import matrix,bareiss
from math import isqrt
from pathlib import Path
from sys import argv

def primes(n=4096):
    for p in range(3,n,2):
        if all(p%k for k in range(2,isqrt(p)+1)):yield p

def reason(a):
    d=bareiss(matrix(a))
    for p in primes():
        if pow(d,(p-1)//2,p)==p-1:
            return (d,p,d%p)
    return (d,0,0)

def prove(state):
    src=Path('state'+state+'.txt')
    out=src.with_suffix('.mod')
    seen=set();res=[];hard=0
    for line in src.read_text().splitlines():
        k=tuple(map(int,line.split()))
        assert k[:2]==(22,10) and len(k)==26 and k not in seen
        seen.add(k)
        d,p,v=reason(k[4:])
        if p==0:hard+=1
        res.append(' '.join(map(str,(d,p,v,*k[2:]))))
    out.write_bytes(''.join(s+'\n' for s in sorted(res)).encode())
    print('state',state,'terminals',len(res),'modular rejections',len(res)-hard,'need other methods',hard)
    return hard

if __name__=='__main__':
    if len(argv)<2:raise ValueError('pass explicit state tags')
    assert not sum(prove(st) for st in argv[1:]), 'uncovered graphs'
