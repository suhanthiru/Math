"""Length-independent exact tests for signed scores involving two positions."""
import gzip
from pathlib import Path
from itertools import combinations

def need(ok,*ctx):
    if not ok:raise ValueError(ctx)

def necklaces(n):
    # Lexicographically least binary necklaces. An extension either
    # continues the current period or breaks it at a 0 by writing 1.
    a=[0]*(n+1)
    def gen(t,p):
        if t>n:
            if n%p==0:yield bytes(a[1:])
            return
        a[t]=a[t-p]
        yield from gen(t+1,p)
        if not a[t]:
            a[t]=1
            yield from gen(t+1,t)
    yield from gen(1,1)

def cycles(n):
    """One representative up to renaming, rotation and reflection.
    Return orbit sizes to check coverage separately by counting."""
    for d in necklaces(n):
        if (2*d.count(1)-n)%3:continue
        inv=d.translate(bytes.maketrans(b'\0\1',b'\1\0'))
        if d>inv:continue
        R={q[i:]+q[:i] for q in (d,inv,d[::-1],inv[::-1]) for i in range(n)}
        if d!=min(R):continue
        # Index the edges by colors modulo three. d[i]=1 means +1.
        w=bytearray(n)
        for i in range(1,n):w[i]=(w[i-1]+2*d[i-1]-1)%3
        need(w[-1]!=w[0])
        yield bytes(w),3*len(R)

def positions(w):
    A=[[],[],[]]
    for i,a in enumerate(w):A[a].append(i)
    return A

def signals(w,A):
    """Canonical signed features. The second entry of a key is zero for
    a single position. Otherwise it is the shorter cyclic distance."""
    n=len(w);full=(1<<n)-1
    for group in A:
        k=len(group)
        if not k:continue
        D=sum(1<<i for i in group)
        E=sum(1<<((n-i)%n) for i in group)
        F={};R={};s={}
        for i in group:
            F[i]=(D>>i)|(D<<(n-i)&full)
            R[i]=((E<<i)&full)|(E>>(n-i))
            s[i]=1 if w[i-1]==w[(i+1)%n] else -1
            yield (min(F[i],R[i]),0),s[i]
        if k<=3:continue
        for i,j in combinations(group,2):
            gap=j-i
            if 2*gap<n:key=(min(F[i],R[j]),gap)
            elif 2*gap>n:key=(min(F[j],R[i]),n-gap)
            else:key=(min(F[i],R[i],F[j],R[j]),gap)
            yield key,s[i]*s[j]

def path(n):
    return Path(f'certificates/paired_{n}.txt.gz')

def read(n):
    W={}
    with gzip.open(path(n),'rt',encoding='ascii') as f:
        for line in f:
            b,d,z=map(int,line.split())
            need((b,d) not in W and 0<b<1<<n and b&1 and 0<=d<=n//2 and b>>d&1 and z)
            W[b,d]=z
    return W

def check(n):
    W=read(n)
    covered=kept=orbits=0;low=None
    for w,r in cycles(n):
        A=positions(w)
        covered+=r
        if any(len(u) in [1,2] for u in A):continue
        score=sum(W.get(key,0)*x for key,x in signals(w,A))
        need(score>=1,w,score)
        low=score if low is None else min(low,score)
        orbits+=1;kept+=r
    need(covered==2**n+2*(-1)**n and orbits)
    print(n,covered,kept,orbits,len(W),low,max(map(abs,W.values())),flush=True)

if __name__=='__main__':
    import sys
    for n in (map(int,sys.argv[1:]) if sys.argv[1:] else range(15,26)):check(n)
