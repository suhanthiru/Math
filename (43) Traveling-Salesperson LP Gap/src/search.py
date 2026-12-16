"""Deterministic counterexample probes beyond the published complete orders.

The search is a sample. Both sides of each fixed-vector optimization are
certified, as are the optimum tour and true SEP value in the resulting
metric (unforced probes). Run src/audit.py on the resulting archive.
"""
from math import lcm,gcd
from itertools import combinations
from collections import Counter,defaultdict
from random import Random
from fractions import Fraction as Q
from functools import lru_cache
import sys,time,json,argparse,gzip
from pathlib import Path
from opt import instance,rows,subtour
from third_round import hierarchy

def validate(b,*msg):
    if not b:raise ValueError(msg)

@lru_cache(None)
def seeds(n):
    return [(i,d,E) for i,(d,E) in enumerate(rows(n)) if d>1]

def splice(x,y,u,v,rng):
    # A north-west-corner transportation matrix. Randomize row and column order.
    D=lcm(x[1],y[1])
    E=[];sides=[]
    a=x[0];n=a+y[0]-2
    for (order,d,edges),cut,off in [(x,u,0),(y,v,a-1)]:
        new=lambda i:i+off-int(i>cut)
        stubs=[]
        for i,j,w in edges:
            w*=D//d
            if cut in (i,j):stubs.append((new(i^j^cut),w))
            else:E.append((new(i),new(j),w))
        rng.shuffle(stubs)
        sides.append([t for t,w in stubs for _ in range(w)])
        validate(len(sides[-1])==2*D)
    cross=Counter(zip(*sides))
    E.extend((i,j,w) for (i,j),w in cross.items())
    g=gcd(D,*(w for i,j,w in E))
    return n,D//g,sorted((i,j,w//g) for i,j,w in E),list(cross)

def binary(n,d,E):
    G=[(i,j) for i,j,w in E for _ in range(w)]
    try: hierarchy(n,G,d,0)
    except ValueError as ex:
        if str(ex)!='not a binary hierarchy':raise
        return False
    return True

def stretch(x,n,rng):
    m,d,E=x
    U=[e for e in E if e[-1]==d]
    validate(n>=m and U)
    counts=Counter(rng.choices(U,k=n-m))
    out=[]
    for i,j,w in E:
        t=counts[i,j,w]
        path=[i,*range(m,m+t),j];m+=t
        out.extend((min(a,b),max(a,b),w) for a,b in zip(path,path[1:]))
    return n,d,sorted(out)

def generation(n,rng):
    # A random linear objective on the full SEP polytope. It is used
    # solely to choose a basic point. The adversarial metric is optimized
    # independently afterwards. Partition the vertices into small clusters.
    A=list(range(n))
    rng.shuffle(A)
    parts=[]
    while A:
        k=rng.choice([3,3,4,5])
        if len(A)<k+3:k=len(A)
        parts.append(set(A[:k]))
        A=A[k:]
    C=[[0]*n for i in range(n)]
    for i,j in combinations(range(n),2):
        same=any({i,j}<=S for S in parts)
        x=rng.randrange(1,10**5)+(0 if same else rng.randrange(3000,100000))
        C[i][j]=C[j][i]=x
    record=subtour(C)
    return n,record['den'],list(map(tuple,record['x']))

def cases(kind,count,seed):
    rng=Random(seed);got=0;tried=0
    seen=set()
    while got<count:
        tried+=1
        if tried>5000+1000*count:raise RuntimeError((kind,count,got))
        n=rng.choice([17,17,17,18,18,19]) if got>=2 else (20 if got==0 else 19)
        if kind=='splice':
            a=rng.choice([8,9,10,11])
            b=n+2-a
            if not 8<=b<=11:continue
            ta,da,E=rng.choice(seeds(a));tb,db,F=rng.choice(seeds(b))
            i=rng.randrange(a);j=rng.randrange(b)
            n,d,E,cross=splice((a,da,E),(b,db,F),i,j,rng)
            desc=dict(a=a,b=b,ta=ta,tb=tb,i=i,j=j,cross=cross)
        elif kind=='random':
            n,d,E=generation(n,rng)
            desc={}
        elif kind=='stretch':
            base=rng.choice([9,10,11])
            t,d,E=rng.choice(seeds(base))
            if not any(w==d for i,j,w in E):continue
            n,d,E=stretch((base,d,E),n,rng)
            desc=dict(base=base,t=t)
        else:raise ValueError(kind)
        excess=len(E)-n
        if not ((10 if kind!='stretch' else 3)<=excess<=14 and d>=2):continue
        if kind!='stretch' and d==2 and got%5!=2:continue
        if kind=='splice' and d==3 and got%3==1:continue
        k=n,d,tuple(E)
        if k in seen:continue
        seen.add(k)
        desc.update(method=kind,serial=got,trial=tried,binary=binary(n,d,E),
                    units=sum(a==d for i,j,a in E),excess=excess)
        got+=1
        yield n,d,E,desc

def run(kind,count,seed,force,output,generator=cases):
    start=time.perf_counter()
    best=defaultdict(Q);idx={};summary=Counter()
    with open(output,'wb') as dest,gzip.GzipFile(mode='wb',fileobj=dest,filename='',mtime=0) as f:
        for j,(n,d,E,desc) in enumerate(generator(kind,count,seed)):
            summary[d]+=1
            if desc['binary']:summary['binary']+=1
            for flag in ([False,True] if force and desc['units'] else [False]):
                r=instance(n,E,d,flag)
                r['origin']=desc
                results={'force' if flag else 'fixed':Q(r['ratio'])}
                if not flag:
                    z=r['lp']
                    value=Q(sum(r['metric'][u][v]*x for u,v,x in z['x']),z['den'])
                    results['true']=r['minimum']/value
                    r['sep_ratio']=str(results['true'])
                    if all(c for c in r['costs']):summary['positive']+=1
                f.write((json.dumps(r,separators=(',',':'))+'\n').encode('ascii'))
                for k,z in results.items():
                    if z>best[k]:
                        best[k]=z;idx[k]=j
                        print('NEW',kind,k,j,z,'n',n,'denom',d,desc,flush=True)
                    if z>Q(4,3):
                        print('STRICT',output,j,k,z,flush=True)
                        raise RuntimeError('priority audit required')
            if j%20==0:print(kind,j+1,'elapsed',round(time.perf_counter()-start,2),flush=True)
    print('SAMPLE',kind,'cases',count,'seed',seed,'forced?',force,'best',
          {k:(str(z),idx[k]) for k,z in best.items()},'summary',dict(summary),
          'seconds',round(time.perf_counter()-start,2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('kind',choices=['splice','stretch','random'])
    p.add_argument('count',type=int)
    p.add_argument('--seed',type=int,default=331427)
    p.add_argument('--force',action='store_true')
    p.add_argument('--output')
    a=p.parse_args()
    run(a.kind,a.count,a.seed,a.force,a.output or f'cert/search_{a.kind}.jsonl.gz')
