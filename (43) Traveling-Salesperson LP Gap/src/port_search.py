"""Adversarial tests of a six-vertex replacement exposing a conditional
obstruction. The exterior in this calculation is entirely unrestricted.
For each proposed support we test tight-cut rank and produce both fixed
metric and compulsory certificates. This is a seeded sample.
"""
import argparse,random,sys
from itertools import permutations,combinations,islice,accumulate
from functools import lru_cache
from math import gcd
from opt import rows
from audit import feasible,rank_mod
from search import binary,validate
import search

# Old vertex incidences are assigned in order across pX0,pX1,pY1,pR0,pR1
# of masses 1-2a-b,a,a+b,1-b,b. Match two cumulative breakpoints of
# the exterior and these five categories. Interior K0,K1,K2,H0,H1
# have weights 1-a-b, a,b,a+b,1-a-b.
M=((1,-2,-1),(0,1,0),(0,1,1),(1,0,-1),(0,0,1))
PORTS=(0,1,3,4,5)
ORDERS=list(permutations(range(5)))

@lru_cache(None)
def choices(p,d):
    stubs=tuple(accumulate(p))[:-1]
    options=set()
    for perm in ORDERS:
        seq=list(accumulate([M[j] for j in perm[:-1]],lambda x,y:tuple(a+b for a,b in zip(x,y))))
        for (u,a,b),(v,c,e) in combinations(seq,2):
            det=a*e-b*c
            if not det:continue
            sign=1 if det>0 else -1;mult=abs(det)
            den=d*mult
            for g,h in combinations(stubs,2):
                x=g-u*d;y=h-v*d
                s=sign*(e*x-b*y);t=sign*(a*y-c*x)
                if s<=0 or t<=0 or 2*(s+t)>=den:continue
                # Prefer a range where the same type of bad input
                # law as in the seven-vertex example is possible.
                if 2*(2*s+t)<den or 2*(s+2*t)<den:continue
                options.add((perm,mult,s,t))
    return sorted(options,key=lambda f:(f[2]!=f[3],f))

def inflate(n,d,E,p,rng,base_id):
    sockets=[(i^j^p,w) for i,j,w in E if p in (i,j)]
    rng.shuffle(sockets)
    widths=tuple(w for u,w in sockets)
    options=choices(widths,d)
    if not options:return
    if rng.random()<.6:
        equal=[x for x in options if x[2]==x[3] and 6*x[2]==x[1]*d]
        if equal:options=equal
    perm,mult,a,b=rng.choice(options)
    D=d*mult
    F=[(i,j,w*mult) for i,j,w in E if p not in (i,j)]
    vertices=[p,*range(n,n+5)]
    def edge(u,v,w):F.append((min(u,v),max(u,v),w))
    for i,j,w in [(2,5,D-a-b),(0,5,a),(1,4,b),(0,2,a+b),(1,3,D-a-b),
                  (0,1,D),(2,3,D),(4,5,D)]:
        edge(vertices[i],vertices[j],w)
    sizes=[D-2*a-b,a,a+b,D-b,b]
    incoming=iter(sockets)
    left=0
    for j in perm:
        s=sizes[j]
        while s:
            if not left:u,w=next(incoming);left=mult*w
            amount=min(left,s)
            edge(u,vertices[PORTS[j]],amount)
            left-=amount;s-=amount
    validate(not left and not list(incoming))
    g=gcd(D,*(w for i,j,w in F))
    D//=g
    F=sorted((i,j,w//g) for i,j,w in F)
    # The rank proof will be repeated in audit.py on all final files.
    # The old point is extreme and the inner weights solve the two
    # independent prefix equations. Full rank is a useful cross-check.
    desc=dict(base=n,base_id=base_id,vertex=p,order=perm,stubs=sockets,a=a//g,b=b//g,
              exact_sixth=6*(a//g)==D==6*(b//g))
    return n+5,D,F,desc

def run_cases(kind,count,seed):
    rng=random.Random(seed)
    for n,part in [(12,(count+1)//2),(13,count//2)]:
        if not part:continue
        # Seeded reservoir from a prescribed prefix. The exact source
        # row and incident ordering are recorded even when they repeat.
        prefix=68000 if n==12 else 125000
        stream=enumerate(islice(rows(n),prefix))
        selection=[]
        for i,(d,E) in stream:
            k=len(E)-n
            if not 3<=d<=12 or not 5<=k<=9:continue
            if len(selection)<6000:selection.append((i,d,E))
            else:
                j=rng.randrange(i+1)
                if j<len(selection):selection[j]=(i,d,E)
        rng.shuffle(selection)
        print('SOURCE',n,len(selection),flush=True)
        got=0
        for i,d,E in selection:
            for p in rng.sample(range(n),n):
                if sum(p in (u,v) for u,v,w in E)<3:continue
                v=inflate(n,d,E,p,rng,i)
                if v is None:continue
                N,D,F,desc=v
                if not 10<=len(F)-N<=14:continue
                desc.update(method=kind,serial=got,binary=binary(N,D,F),
                            units=sum(a==D for i,j,a in F),excess=len(F)-N)
                # Test rank on a small set of lifted tight cuts before
                # keeping the sample; audit.py enumerates every cut.
                labels=[p,*range(n,n+5)]
                def cut(A):
                    return sum(1<<j for j,(u,v,w) in enumerate(F) if (u in A)!=(v in A))
                tight=[cut({u}) for u in range(N)]
                def push(A):
                    B=cut(A)
                    if sum(w for j,(u,v,w) in enumerate(F) if B>>j&1)==2*D:tight.append(B)
                for h in (0,2,4):push({labels[h],labels[h+1]})
                push(set(labels[:4]));push(set(labels))
                base=[j for j in range(n) if j!=p]
                for h in range(2,len(base)):
                    for A in combinations(base,h):push(set(A))
                    if rank_mod(tight,len(F)):break
                if not rank_mod(tight,len(F)):continue
                yield v
                got+=1
                break
            if got==part:break
        validate(got==part,'insufficient port examples',n,part,got)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--count',type=int,default=200)
    p.add_argument('--seed',type=int,default=821765)
    p.add_argument('--output',default='cert/search_ports.jsonl.gz')
    a=p.parse_args()
    search.run('ports',a.count,a.seed,True,a.output,generator=run_cases)
