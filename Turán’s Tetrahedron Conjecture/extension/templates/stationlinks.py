"""Possible full links around a family of tight stationary cores."""
from itertools import combinations,product,combinations_with_replacement as cr
from functools import cache
from collections import Counter
C=range(3)
@cache
def base(s,i,j,k):
    vs=(i,j,k)
    if len(set(a%3 for a in vs))==1:return False
    return not any(all((vs[l]-a)%3==s[min(a,vs[l])//3]%3 for l in C if l!=r) for r,a in enumerate(vs))
def state(s,j,g,h): # v a new colour, g predecessor, h successor
    return (g,h,(h-g)%3==s[j]%3)
def inner(s,g,a,b):
    return a==g if a==b else (g-s)%3 in (a,b)
def fields(s):
    return tuple((g,h) for g in C for h in C if g!=h)
def zz(m,i,j):
    return (m>>(i*3+j))&1
@cache
def between(s,x,y):
    g,h=x;u,v=y
    # i in first layer, j in second. Cardinalities of pair completion sets
    a=tuple(2-(u==(i-s[0])%3) for i in C)
    b=tuple(2-(g==(j-s[0])%3) for j in C)
    res=[]
    for k in combinations(range(9),5):
        m=sum(1<<j for j in k)
        if zz(m,h,v):continue
        if any(sum(zz(m,i,j) for j in C)!=a[i] or sum(zz(m,j,i) for j in C)!=b[i] for i in C):continue
        if any(base(s,i,j,r+3) and inner(s[0],g,i,j) and zz(m,i,r) and zz(m,j,r) for i,j in cr(C,2) for r in C):continue
        if any(base(s,i+3,j+3,r) and inner(s[1],u,i,j) and zz(m,r,i) and zz(m,r,j) for i,j in cr(C,2) for r in C):continue
        res.append(m)
    return tuple(res)
@cache
def three(s,m,n,o):
    return all(not (zz(m,i,j) and zz(n,i,k) and zz(o,j,k) and base(s,i,j+3,k+6)) for i,j,k in product(C,repeat=3))
def links(s):
    d={}
    def rec(x):
        a=len(x)
        if a==len(s):
            yield x,d.copy()
            return
        for y in fields(s[a]):
            if a==0 and y[0]!=0:continue # cyclic rotation
            for cols in product(*(between((s[i],s[a]),x[i],y) for i in range(a))):
                if all(three((s[i],s[j],s[a]),d[i,j],cols[i],cols[j]) for i,j in combinations(range(a),2)):
                    for i in range(a):d[i,a]=cols[i]
                    yield from rec(x+(y,))
    yield from rec(())
def patterns(s):
    o={}
    for z in C:
        for r in range(len(s)+1):
            for e in (1,-1):
                t=tuple((s[i] if i<r else e) for i in range(len(s)))
                g=tuple(((z-a)%3,(z+a)%3) for a in t)
                if g[0][0]!=0:continue
                d={}
                for i,j in combinations(range(len(s)),2):
                    X=(3*r+z)
                    def bit(a,b):
                        V=(a,b,z)
                        if len(set(V))==1:return False
                        return not (((b-a-s[i])%3==(z-a-t[i])%3==0) or
                                    ((a-b-s[i])%3==(z-b-t[j])%3==0) or
                                    ((a-z-t[i])%3==(b-z-t[j])%3==0))
                    d[i,j]=sum(1<<(a*3+b) for a,b in product(C,repeat=2) if bit(a,b))
                o[(g,tuple(sorted(d.items())))]=z,r,e
    return o
def show(s):
    vals=Counter();p=patterns(s);other=Counter();ks=Counter()
    for x,d in links(s):
        vals[x]+=1
        ks[tuple(g for g,h in x)]+=1
        if (x,tuple(sorted(d.items()))) not in p:other[x]+=1
    print(''.join('+' if a==1 else '-' for a in s),sum(vals.values()),len(vals),len(ks),'pattern',len(p),'other',sum(other.values()),len(other))
    if len(s)<=3:print(ks,other)
if __name__=='__main__':
    for i in range(1,11):
        show(tuple((-1)**j for j in range(i)))
    show((1,1))
    show((1,-1,-1))
