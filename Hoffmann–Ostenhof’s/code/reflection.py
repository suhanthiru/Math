"""Exact triple-position certificates, and ranks on surviving words."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
from check_weights import read,features,allwords,require

def cases():
    for n in range(5,13):
        for a in range(1,n//3+1):
            for b in range(a,(n-a)//2+1):
                c=n-a-b
                if (a,b,c) not in [(3,3,3),(3,4,4),(4,4,4)]:
                    yield n,(0,a,a+b)

def shape(w,J):
    n=len(w)
    lengths=[(J[(j+2)%3]-J[(j+1)%3])%n for j in range(3)]
    radii=[n//2-y for y in lengths]
    if min(radii)<0:return False
    if not n%2 and min(radii)==0:
        i=J[(radii.index(0)+1)%3]
        return all(w[k]==w[(2*i-k)%n] for k in range(n))
    middle=set()
    for i,d in zip(J,radii):
        if not n%2:middle.add(w[(i+d)%n])
        if any(w[(i-k)%n]!=w[(i+k)%n] for k in range(1,d+n%2)):
            return False
    return len(middle)<=1

def rank(cols,p=101):
    pivots={}
    for col in cols:
        u=dict(col)
        while u:
            j=min(u)
            if j not in pivots:
                s=pow(u[j],-1,p)
                pivots[j]={k:s*v%p for k,v in u.items()}
                break
            s=u[j]
            for k,v in pivots[j].items():
                u[k]=(u.get(k,0)-s*v)%p
                if not u[k]:del u[k]
    return len(pivots)

def verify():
    table=read(Path('certificates/reflection.txt'))
    require(set(table)==set(cases()),'case inventory')
    tot=Counter()
    words={n:list(allwords(n)) for n in range(5,13)}
    for (n,J),tab in table.items():
        survivors=[];sums=defaultdict(int)
        for w in words[n]:
            col={k:v for k,v in features(w) if k[0] not in J}
            s=sum(v*tab.get(k,0) for k,v in col.items())
            require(s>=0 and (s==0)==shape(w,J),(n,J,w,s))
            if not s and w[:2]==(0,1):
                survivors.append(col)
                for k,v in col.items():sums[k]+=v
        a=J[1]; b=J[2]-a; c=n-J[2]
        need=0 if 2*c>n else 2**(n//2-1)
        require(len(survivors)==need and not any(sums.values()),(n,J,need))
        r=rank(survivors)
        require(r==max(0,need-1),(n,J,r))
        print(n,(a,b,c),len(tab),len(words[n]),need,r)
        tot.update(cases=1,scores=len(words[n]),entries=len(tab),balanced=int(bool(need)))
    print(tot)

if __name__=='__main__':verify()
