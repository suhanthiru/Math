"""Look for arithmetic obstructions to 22-column completions. Run in ten."""
from math import isqrt
from pathlib import Path
from collections import Counter
from sys import argv

def matrix(a):
    assert len(a)==22
    assert all(x.bit_count()==10 for x in a)
    assert all(a[i]>>j&1==a[j]>>i&1 for i in range(22) for j in range(22))
    v=[[11*(i==j)+10-(a[i]>>j&1)-(a[i]&a[j]).bit_count() for j in range(22)] for i in range(22)]
    assert all(row[i]==11 and sum(row)==121 for i,row in enumerate(v))
    return v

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
                assert r==0
                m[i][j]=v
        d=x
    return sign*m[-1][-1]

def scan(path):
    cnt=Counter()
    survivors=[]
    for line in Path(path).read_text().splitlines():
        n,t,i,j,*a=map(int,line.split())
        assert (n,t)==(22,10)
        d=bareiss(matrix(a))
        cnt[d]+=1
        if d>=0 and isqrt(d)**2==d:
            survivors.append((i,j,d,a))
    print(path,'labelled',sum(cnt.values()),'distinct determinants',len(cnt),'squares',len(survivors),'singular',cnt[0],flush=True)
    print(cnt.most_common(8))
    for i,j,d,a in survivors[:2]:print(i,j,d,a)
    return survivors

if __name__=='__main__':
    paths=argv[1:] or sorted(Path.cwd().glob('state*.txt'))
    for p in paths:
        if Path(p).stat().st_size: scan(p)
