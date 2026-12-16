"""Completion sets in the intersection of two cloned links to a balanced chain."""
from stationlinks import *
@cache
def possibilities(s,v,w):
    def g(i,a):return (a-s[min(i,a//3)])%3
    def options(i):
        return list(combinations(range(3*i,3*i+3),2-(g(i,v)==g(i,w))))
    def good(A,B):
        return not any(base(s,u,a,b) and base(s,t,a,b) for a,b in product(A,B) for u,t in [(v,w)])
    def rec(N,i):
        if i==len(s):yield N;return
        for z in options(i):
            if good(z,z) and good(z,N):yield from rec(N+z,i+1)
    N=tuple(i for i in range(3*len(s)) if base(s,v,w,i))
    z=tuple(rec((),0));assert N in z
    return (N,)+tuple(t for t in z if t!=N)
def showpairs(n):
    s=tuple((-1)**j for j in range(n))
    for i in range(n):
        for j in range(i,n):
            for b in C:
                v=3*i;w=3*j+b
                p=possibilities(s,v,w)
                def fmt(a):
                    return '.'.join(''.join(str(t%3) for t in a if t//3==k) for k in range(n))
                print(v,w,len(p),*map(fmt,p))
if __name__=='__main__':
    showpairs(4)
