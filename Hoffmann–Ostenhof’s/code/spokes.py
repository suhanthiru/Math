"""Check integer inequalities for triple spoke coincidences on paths."""
from itertools import product
from pathlib import Path

def check(cond,*ctx):
    if not cond:raise ValueError(ctx)

def read():
    tables={}
    for line in Path('certificates/spokes.txt').read_text('ascii').splitlines():
        p=line.split()
        if p[0]=='case':
            n,a=map(int,p[1:])
            check((n,a) not in tables,'duplicate',line)
            t=tables[n,a]={}
        else:
            i,m,z=map(int,p)
            check(z and 1<=i<n-1 and 0<m<1<<n and (m>>i)&1 and (i,m) not in t,line)
            t[i,m]=z
    check(set(tables)=={(n,a) for n in range(4,12) for a in range(1,(n-2)//2+1)})
    return tables

def words(n):
    for x in (1,2,3):
        for selectors in product((0,1),repeat=n-1):
            w=[x]
            for b in selectors:
                w.append([y for y in (1,2,3) if y!=w[-1]][b])
            yield w

def main():
    tables=read()
    total=checked=weight=0
    for (n,a),t in tables.items():
        s=[]
        for w in words(n):
            total+=1
            if w[0]^w[1]==w[a]^w[a+1]==w[-2]^w[-1]:continue
            masks=[0]*4
            for j,z in enumerate(w):masks[z]|=1<<j
            val=sum((1 if w[i-1]==w[i+1] else -1)*t.get((i,masks[w[i]]),0)
                    for i in range(1,n-1))
            check(val>=1,n,a,w,val)
            s.append(val)
        print('edges',n,'middle',a,'scores',len(s),'minimum',min(s),'weights',len(t))
        checked+=len(s);weight+=len(t)
    print('blocks',len(tables),'labeled words',total,'strict inequalities',checked,'weights',weight)
    # Translate and reflect each triple in the advertised range.
    for n in range(4,12):
        for i in range(n-3):
            for j in range(i+1,n-2):
                for k in range(j+1,n-1):
                    check((k-i+2,min(j-i,k-j)) in tables,'coverage',n,i,j,k)

if __name__=='__main__':main()
