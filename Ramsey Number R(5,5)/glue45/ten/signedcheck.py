"""Finite signed-support test for a regular graph with few codegree deficits."""
from collections import Counter
from itertools import combinations
from math import gcd,isqrt
def bareiss(b):
    m=[row.copy() for row in b]
    n=len(m);d=1;sign=1
    for k in range(n-1):
        if m[k][k]==0:
            i=next((j for j in range(k+1,n) if m[j][k]),None)
            if i is None:return 0
            m[k],m[i]=m[i],m[k];sign*=-1
        x=m[k][k]
        for i in range(k+1,n):
            y=m[i][k]
            for j in range(k+1,n):
                v,r=divmod(x*m[i][j]-y*m[k][j],d)
                if r!=0:raise ArithmeticError('non-integral Bareiss step')
                m[i][j]=v
        d=x
    return sign*m[-1][-1]

def partition(b,cap=1):
    if b==0:yield ();return
    for i in range(cap,b+1):
        for v in partition(b-i,i):yield (i+1,)+v

def rank(matrix):
    m=[r.copy() for r in matrix];n=len(m);k=0
    for i in range(n):
        head=next((j for j in range(k,n) if m[j][i]),None)
        if head is None:continue
        m[head],m[k]=m[k],m[head]
        for j in range(k+1,n):
            if not m[j][i]:continue
            d=gcd(m[k][i],m[j][i])
            a=m[k][i]//d;b=m[j][i]//d
            m[j]=[a*x-b*y for x,y in zip(m[j],m[k])]
        k+=1
    return k

def diag(m,a=0,b=1):
    return [[a*(i==j)+b*x for j,x in enumerate(row)] for i,row in enumerate(m)]

def high(w):
    n=len(w);m=[[0]*n for i in w]
    plus=list(w);minus=list(w)
    vec=list(combinations(range(n),2))
    def walk(k):
        if k==len(vec):
            # A heavy vertex with more than one same-sign light neighbour has a heavy
            # mate and their remaining two sign counts have opposite order.
            for i in range(n):
                if plus[i]+minus[i]>=2 and (plus[i],minus[i])!=(1,1):
                    if not any(j!=i and plus[i]==minus[j] and plus[j]==minus[i] for j in range(n)):return
            yield [r.copy() for r in m],tuple(zip(plus,minus))
            return
        i,j=vec[k]
        # Keep a representative minimizing the upper triangle under equal-weight permutations.
        lower=-min(7,minus[i],minus[j])
        if j>i+1 and w[j]==w[j-1] and all(m[v][j]==m[v][j-1] for v in range(i)):
            lower=max(lower,m[i][j-1])
        for x in range(lower,min(3,plus[i],plus[j])+1):
            m[i][j]=m[j][i]=x
            v=plus if x>0 else minus
            v[i]-=abs(x);v[j]-=abs(x)
            yield from walk(k+1)
            v[i]+=abs(x);v[j]+=abs(x)
    yield from walk(0)

def insert(m,values):
    n=len(m)
    for i in range(n):m[i].append(0)
    m.append([0]*(n+1))
    for j,x in values:m[n][j]=m[j][n]=x
    return n

def tails(s,h,cap):
    # Each vertex of the heavy core is either inactive, supports a 4-cycle
    # with three light vertices, or belongs to a pair of path endpoints.
    def visit(active,a):
        t=len(a)
        if t>s:return
        if not active:
            if (s-t)%4==0:yield a,(s-t)//4
            return
        i,*rest=active;x,y=cap[i]
        if x+y==0:
            yield from visit(rest,a)
            return
        if x==y==1:
            b=[r.copy() for r in a]
            u=insert(b,[(i,1)]);v=insert(b,[(i,-1)])
            insert(b,[(u,-1),(v,1)])
            yield from visit(rest,b)
        for j in rest:
            todo=[k for k in rest if k!=j]
            if cap[j]==(y,x) and x+y<=s-24+2*h[i][j]:
                b=[r.copy() for r in a]
                for sign in [1]*x+[-1]*y:insert(b,[(i,sign),(j,-sign)])
                yield from visit(todo,b)
            if x+y==1 and cap[j]==(x,y):
                b=[r.copy() for r in a]
                u=insert(b,[(i,x-y)]);insert(b,[(u,y-x),(j,x-y)])
                yield from visit(todo,b)
    yield from visit(list(range(len(h))),h)

def verdict(s,m,c):
    t=len(m)
    for i,a in enumerate(m):
        if sum(a)!=0 or a[i]!=0:raise ArithmeticError('unbalanced graph')
    r=rank(m)+2*c
    if r%2 or 45*r+s-r-s%2>s*(s-1):return 'rank'
    p=t-rank(diag(m,-2))+c
    q=t-rank(diag(m,2))+c
    if p%2 or q%2:return 'multiplicity'
    if 45*(r-p-q)-8*(p-q)>t*(t-1):return 'restricted'
    d=(bareiss(diag(m,45,4)) if m else 1)*(37*53)**c
    if d%(45**(t-r+2*c)):raise ArithmeticError('kernel')
    d//=45**(t-r+2*c)
    if d<0 or isqrt(d)**2!=d:return 'det'
    return 'open'

def main(W):
    for s in reversed(range(25,min(30,2*W)+1)):
        if 33-s<=(3+2*W-s)//2:raise ArithmeticError('three mates possible')
        out=Counter()
        for w in partition(2*W-s):
            for h,cap in high(w):
                out['core']+=1
                for m,c in tails(s,h,cap):
                    if sum(abs(x) for row in m for x in row)+8*c!=4*W:
                        raise ArithmeticError('weight')
                    if len(m)+4*c!=s:raise ArithmeticError('support')
                    result=verdict(s,m,c)
                    if result=='open':raise ArithmeticError((s,m,c))
                    out[result]+=1
        print('W',W,'s',s,dict(out),flush=True)
        yield out.total()-out['core']

if __name__=='__main__':
    checked=sum(sum(main(w)) for w in range(13,17))
    if checked<1:raise ArithmeticError('empty enumeration')
    print('VERIFIED',checked,'heavy-first completions')
