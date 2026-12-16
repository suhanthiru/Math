"""Trust only exact arithmetic, with no imports from the LP or graph solver.

A table row gives an integer for (marked position, bitset of positions
with the same color). At an exceptional position the weight must vanish.
All other unstated entries are zero. Indexing starts at zero.
"""
from itertools import product
from pathlib import Path

def require(b,msg):
    if not b: raise ValueError(msg)

def read(path):
    cases={}
    for line in path.read_text(encoding='ascii').splitlines():
        a=line.split()
        if a[0]=='case':
            n,*spared=map(int,a[1:])
            key=(n,tuple(spared))
            require(key not in cases and 2<=n<=13,'duplicate or out-of-range case')
            tab=cases[key]={}
        else:
            i,m,v=map(int,a)
            require(0<=i<n and i not in spared and 1<=m<2**n and (m>>i)&1,
                    ('bad position or mask',line))
            require(v and (i,m) not in tab,'zero or duplicate entry')
            tab[i,m]=v
    return cases

def allwords(n):
    # All labeled proper words. From the current name 0,1,2, both other
    # names are obtained by adding one or two modulo three.
    for first in (0,1,2):
        for deltas in product((1,2),repeat=n-1):
            w=[first]
            for d in deltas: w.append((w[-1]+d)%3)
            if w[-1]!=w[0]: yield tuple(w)

def features(w):
    masks=[0,0,0]
    for i,c in enumerate(w): masks[c]|=1<<i
    for i,c in enumerate(w):
        yield (i,masks[c]), (1 if w[i-1]==w[(i+1)%len(w)] else -1)

def verify():
    for mode in ['basic','sharp','positions']:
        cases=read(Path('certificates')/(mode+'.txt'))
        expected=set()
        for n in range(2,14):
            if mode=='basic': expected.add((n,()))
            elif mode=='sharp' and n%2==0: expected.add((n,(0,)))
            elif mode=='sharp':
                for j in range(1,n//2+1): expected.add((n,(0,j)))
            elif mode=='positions':
                if n%2==0:
                    for j in range(1,n//2): expected.add((n,(0,j)))
                if 5<=n<=12:expected.add((n,(0,1,2)))
        require(set(cases)==expected,'case coverage')
        total=0
        for (n,spared),tab in cases.items():
            count=0; smallest=None
            for w in allwords(n):
                x=sum(s*tab.get(z,0) for z,s in features(w))
                require(x>0,(mode,n,spared,w,x))
                smallest=x if smallest is None else min(smallest,x)
                count+=1
            require(count==2**n+2*(-1)**n,'word count')
            total+=count
            print(f'{mode:5} n={n:2} except={str(spared):8} words={count:4} '
                  f'nonzero={len(tab):4} max_abs={max(map(abs,tab.values())):4} min={smallest}')
        print(f'{mode}: {len(cases)} cases, {total} strictly positive scores')
if __name__=='__main__':verify()
