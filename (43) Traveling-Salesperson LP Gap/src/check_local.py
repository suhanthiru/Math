"""Standard-library checker. Requires no solver, floating point or graph package.
Run with python -O as well. All logical tests use explicit exceptions.
"""
import argparse, gzip, json, sys, time
from pathlib import Path
from collections import Counter
from functools import lru_cache


def must(test, what='invalid certificate'):
    if not test: raise ValueError(what)


def integer(x):
    must(type(x) is int,'integer required')
    return x


def tuples(line):
    return [tuple(e) for e in json.loads(line)]


def graph(n,E):
    must(len(E)==2*n and len(set(E))==2*n,'size or repeated edges')
    star=[0]*n
    for i,(a,b) in enumerate(E):
        must(0<=integer(a)<integer(b)<n,'vertex')
        star[a]+=1<<i;star[b]+=1<<i
    must(all(x.bit_count()==4 for x in star),'degree')
    return star


def proper_cuts(n,star):
    # Cut separating a subset from vertex n-1. Gray code changes one bit.
    mask=0
    for j in range(1,1<<(n-1)):
        mask^=star[(j&-j).bit_length()-1]
        if mask.bit_count()<6:
            sz=(j^(j>>1)).bit_count()
            if 1<sz<n-1:return False
    return True


def missing(n,p,boxes):
    """Cartesian coverage by Shannon expansion, independent of search."""
    choices=[i for i in range(n) if i!=p]
    def check(indices,active,prefix):
        if not active:return prefix
        if any(all(boxes[k][v]==7 for v in indices) for k in active):return None
        must(indices,'uncovered empty product')
        v=indices[0]
        for j in range(3):
            ys=tuple(k for k in active if boxes[k][v]&(1<<j))
            fail=check(indices[1:],ys,prefix+[(v,j)])
            if fail is not None:return fail
        return None
    live=[i for i in choices if any(box[i]!=7 for box in boxes)]
    return check(live,range(len(boxes)),[])


def prepare(n,E,stars,p):
    full=(1<<(2*n))-1
    # Component check via a flood starting at one internal vertex
    target=(1<<n)-1 if p<0 else (1<<n)-1-(1<<p)
    endpoints=[(1<<a)|(1<<b) for a,b in E]
    outer=0 if p<0 else stars[p]
    @lru_cache(None)
    def connected(s):
        must(not s&outer)
        seen=todo=target&-target
        while todo:
            bit=todo&-todo
            todo-=bit
            incident=s&stars[bit.bit_length()-1]
            while incident:
                low=incident&-incident
                incident-=low
                new=endpoints[low.bit_length()-1]&~seen
                seen|=new;todo|=new
        must(seen==target,'disconnected internal outcome')

    lookup=[]
    for st in stars:
        a,b,c,d=[1<<k for k in range(2*n) if st>>k&1]
        lookup.append({a+b:0,c+d:0,a+c:1,b+d:1,a+d:2,b+c:2,0:3,st:3})
    @lru_cache(None)
    def labels(f):
        # Undefined for an odd degree
        return tuple(lookup[i][st&f] for i,st in enumerate(stars))

    def check(terms,h):
        count=[[0]*4 for _ in range(n)]
        D=[0]*(2*n)
        W=0
        for w,f,a,b in terms:
            must(integer(w)>0 and 0<=integer(f)<=full and 0<=integer(a)<=full and 0<=integer(b)<=full)
            must((a&f)==0 and (b&~f)==0 and not (a|b)&outer,'invalid double')
            connected((f|a)&~outer)
            connected(((full^f)|b)&~outer)
            W+=w
            for row,i in zip(count,labels(f)):row[i]+=w
            dbl=a|b
            while dbl:
                e=dbl&-dbl; dbl-=e; D[e.bit_length()-1]+=w
        must(W>0 and 6*max(D)<=W,'load exceeds 2/3')
        box=[]
        for v,row in enumerate(count):
            if v==p:
                r=[2,2,2,0] if h==-1 else [1,1,1,1]
                if h!=-1:r[h]=3
                must([6*z for z in row]==[W*z for z in r],'input mismatch')
                box.append(7)
            else:
                d=row[3]
                must(6*d<=W,'bias cap')
                z=[3*(x+d)-W for x in row[:3]]
                must(min(z)>=0 and sum(z)==6*d,'not a mixture')
                q=sum(1<<j for j,y in enumerate(z) if not y)
                must(q>0,'no admitted child partition')
                box.append(q)
        return box,W
    return check


def verify(n,E,entry,center=False,check_graph=True):
    trans,records=entry
    stars=graph(n,E)
    if check_graph:must(proper_cuts(n,stars),'nontrivial cut too small')
    roots=set()
    stats=Counter()
    largest=0
    for p,Fs in records:
        must(integer(p) not in roots and (p==-1 if center else 0<=p<n),'root')
        roots.add(p)
        test=prepare(n,E,stars,p)
        must(len(Fs)==(1 if center else 4),'number of law families')
        for h,family in enumerate(Fs,-1):
            boxes=[]
            for cert in family:
                box,W=test(cert,h)
                largest=max(largest,W)
                boxes.append(box)
                stats['terms']+=len(cert)
            fail=missing(n,p,boxes)
            must(fail is None,('uncovered assignment',p,h,fail))
            stats['witnesses']+=len(family)
            stats['families']+=1
            stats['one_box']+=len(family)==1
    stats['records']=len(roots)
    stats['graphs']=1
    if center:must(roots=={-1} and trans==[],'center')
    else:
        covered=set(roots)
        for perm in trans:
            must(sorted(map(integer,perm))==list(range(n)))
            must({tuple(sorted((perm[u],perm[v]))) for u,v in E}==set(E),'nonautomorphism')
            covered.update(perm[v] for v in roots)
        must(len(covered)==n,'missing root')
    return stats,largest


def run(n,center=False,check_graph=True):
    key=('center' if center else 'rooted')+str(n)
    t0=time.perf_counter()
    total=Counter(); maximum=0
    with Path(f'data/prime{n}.jsonl').open() as src, gzip.open(f'cert/{key}.jsonl.gz','rt') as proof:
        for idx,line in enumerate(src):
            E=tuples(line)
            i,perms,rows=json.loads(proof.readline())
            must(integer(i)==idx,'wrong graph id')
            try:counts,W=verify(n,E,(perms,rows),center,check_graph)
            except Exception as ex:raise RuntimeError(f'{key} graph {i}') from ex
            total.update(counts)
            maximum=max(maximum,W)
        must(not proof.readline(),'extra records')
    must(total['graphs']>0)
    print(key,dict(total),'max W',maximum,'seconds',round(time.perf_counter()-t0,2),flush=True)
    return total

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',nargs='+',type=int)
    parser.add_argument('--center',action='store_true')
    a=parser.parse_args()
    totals=Counter()
    for n in a.n:totals.update(run(n,a.center))
    print('OK',dict(totals))
