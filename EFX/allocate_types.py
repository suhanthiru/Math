"""Find a complete EFX0 count matrix for the two three-type theorems.
Usage: python allocate_types.py "[1000,10,2]" "[[2,1,3],[1,2,0],[3,1,2],[0,0,0]]"
Values must be integer or exact decimal/rational strings in JSON.
"""
from functools import lru_cache
from pathlib import Path
import json, gzip, sys
from baseline import profile

@lru_cache(maxsize=4)
def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def check(m,v,x):
    if len(x)!=4 or any(len(b)!=len(m) or any(type(t)!=int or t<0 for t in b) for b in x):
        raise ValueError("malformed allocation")
    if tuple(map(sum,zip(*x)))!=tuple(m):
        raise ValueError("incomplete allocation")
    for i,row in enumerate(v):
        val=[sum(a*b for a,b in zip(row,p)) for p in x]
        for j,p in enumerate(x):
            for t,k in enumerate(p):
                if k and val[i]+row[t]<val[j]:
                    raise ValueError(("EFX0 violation",i,j,t))

def allocate(m,values):
    v=profile(values)
    if (len(v)!=4 or not 1<=len(m)<=3 or len(m)!=len(v[0])
            or any(type(k)!=int or k<0 for k in m)):
        raise ValueError("expected four rows and one to three nonnegative counts")
    n=list(m)
    x=[[0]*len(m) for _ in range(4)]
    # Strip as many repeated favorite rounds as can use the same assignment.
    # There are only three types. A round batch leaves a type with <=3 copies
    # or eliminates one entirely. The lifting lemma will apply in reverse.
    while sum(n)>20 and min(k for k in n if k)>3:
        fav=[max((t for t,k in enumerate(n) if k),key=row.__getitem__) for row in v]
        q=min(n[t]//fav.count(t) for t in set(fav))
        for i,t in enumerate(fav):
            n[t]-=q
            x[i][t]+=q
    if sum(n)<=3:
        for i,t in enumerate(t for t,k in enumerate(n) for _ in range(k)):
            x[i][t]+=1
    else:
        # Split off physically distinct copies with identical values if needed.
        groups=[(k,t) for t,k in enumerate(n) if k]
        while len(groups)<3:
            groups.sort()
            k,t=groups.pop()
            groups.extend([(1,t),(k-1,t)])
        groups.sort(reverse=True)
        if sum(n)<=20:
            short=groups
            path=Path(f'certs{sum(n)}')/('cert_n4_'+'_'.join(str(k) for k,t in groups)+'.json.gz')
        else:
            for row in v:
                if any(k>=6 and 3*row[t]<max(row[u] for _,u in groups) for k,t in groups):
                    raise ValueError("outside certified region after favorite reduction")
            short=[(k if k<6 else 6+(k-6)%4,t) for k,t in groups]
            path=Path("extension")/("r3_h6_"+'_'.join(map(str,sorted((k for k,t in short),reverse=True)))+'.json.gz')
        order=sorted(range(3),key=lambda h:-short[h][0])
        data=load(path)
        if data['n']!=4 or data['m']!=[short[h][0] for h in order]:
            raise ValueError("header")
        node=data['tree']
        while node[0]=='S':
            _,i,d,ge,le=node
            delta=sum(z*v[i][short[h][1]] for h,z in zip(order,d))
            node=ge if delta>=0 else le
        if node[0]!='L': raise ValueError("invalid tree")
        for i,b in enumerate(node[1]):
            for h,z in zip(order,b):
                k,t=short[h]
                x[i][t]+=z+(groups[h][0]-k)//4
    check(m,v,x)
    return x

if __name__=='__main__':
    print(json.dumps(allocate(json.loads(sys.argv[1]),json.loads(sys.argv[2]))))
