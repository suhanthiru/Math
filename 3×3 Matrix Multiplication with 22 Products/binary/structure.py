from geo import *
from upper import *
from crosslift import *
from tangent import affine

def analyze(s):
    z=[]
    for k in range(3):
        vals=[v[k] for v in s]
        t=Counter(rk[x]for x in vals)
        z.append((t[1],t[2],t[3],len(set(vals))))
    r=[(a if rk[a]==1 else a^I,b,c)for a,b,c in s]
    assert all(rk[a]==1 for a,b,c in r)
    m=affine(r,I);r0=len(basis((m>>(9*j))&511 for j in range(9)))
    f=[(sum(1<<i for i,x in enumerate(f3(a))if x),sum(1<<i for i,x in enumerate(f3(tr(a)))if x))for a,b,c in r]
    h=[sum(v<<(9*i)for i in bits(u))for (u,w),(a,v,y)in zip(f,r)]
    k=[sum(y<<(9*i)for i in bits(w))for (u,w),(a,v,y)in zip(f,r)]
    z.append((r0,len(basis(h)),len(basis(k))))
    z.append(tuple(sorted(Counter(u for u,v in f).values())))
    z.append(tuple(sorted(Counter(v for u,v in f).values())))
    z.append(sum(dot(u,v)for u,v in f))
    z.append(tuple(Counter(rk[mul(b,c)]for a,b,c in s)[i]for i in range(4)))
    return z
if __name__=='__main__':
    hist=defaultdict(Counter)
    for row in Path('first8.txt').read_text().splitlines():
        vals=list(map(int,row.split()))
        q=analyze(list(zip(vals[::3],vals[1::3],vals[2::3])))
        for i,key in enumerate(q):hist[i][key]+=1
    for i,co in hist.items():print(i,co.most_common(6))

