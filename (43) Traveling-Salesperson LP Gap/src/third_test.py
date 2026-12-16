"""Coverage of the binary subfamily in the supplied Bonn lists.
Also construct infinite third-integral examples by splicing and subdivision.
"""
import random,sys,json,time,argparse,hashlib
from itertools import combinations
from collections import Counter
from pathlib import Path
from third_round import round_thirds, hierarchy,verify,elementary_checks,require


def third_rows(n):
    edges=list(combinations(range(n),2))
    with open(f'data/vertices{n}.txt',encoding='ascii') as inp:
        j=0
        for line in inp:
            if line[0]=='c' or not line.strip():continue
            labels={'0/1':0,'1/3':1,'2/3':2,'1/1':3}
            if '1/3' in line and all(s in labels for s in line.split()):
                w=[labels[s] for s in line.split()]
                require(len(w)==len(edges),'file')
                yield j,[(a,b,x) for (a,b),x in zip(edges,w) if x]
            j+=1


def corpus(n):
    good=0;bad=0;start=time.perf_counter(); sha=hashlib.sha256()
    tables=json.loads(Path('cert/third.json').read_text())
    elementary_checks(tables)
    for j,E in third_rows(n):
        try:
            R=round_thirds(n,E,0,tables)
            good+=1
            sha.update(str(j).encode('ascii')+b'\n')
        except ValueError as ex:
            if str(ex)!='not a binary hierarchy':raise
            bad+=1
    print('THIRD',n,'denominator 3',good+bad,'binary',good,'other',bad,
          'binary index SHA256',sha.hexdigest(),'seconds',round(time.perf_counter()-start,2),flush=True)


def splice(a,b,u,v,rng=None):
    """Join two labelled graphs by deleting vertices u,v and matching stubs.
    Contiguous sorted stubs give a forest as the transportation matrix support.
    """
    n,E=a;m,F=b
    new=[];sides=[]
    for G,cut,off in [(E,u,0),(F,v,n-1)]:
        stubs=[]
        def node(i):return off+i-(i>cut)
        for i,j,w in G:
            if i==cut or j==cut:
                stubs+=[node(i^j^cut)]*w
            else:new.append((node(i),node(j),w))
        require(len(stubs)==6,'splice degree')
        sides.append(sorted(stubs))
    if rng is not None:rng.shuffle(sides[1])
    new.extend((i,j,w) for (i,j),w in Counter(zip(*sides)).items())
    return n+m-2,sorted(new)


def extend(n,E,steps):
    """Add 'steps' internal vertices to one unit edge."""
    e=next(e for e in E if e[2]==3)
    i,j,_=e
    path=[i,*range(n,n+steps),j]
    return n+steps,sorted([p for p in E if p!=e]+[(min(s,t),max(s,t),3) for s,t in zip(path,path[1:])])


def examples():
    base=(8,next(third_rows(8))[1])
    tri=base
    rng=random.Random(104729)
    for k in range(1,12):
        n,E=tri
        if k in (1,2,3,5,8,11):
            yield f'splice{k}',tri
        tri=splice(tri,base,rng.randrange(n),rng.randrange(8))
    for size in (17,19,20,61,257):
        yield f'stretch{size}',extend(*base,size-8)


def check_examples():
    with open('cert/third_examples.jsonl','w',encoding='ascii') as file:
        for tag,(n,E) in examples():
            R=round_thirds(n,E)
            for root in range(1,n if n<22 else 4):
                round_thirds(n,E,root)
            print('EXAMPLE',tag,n,len(E),'OK',flush=True)
            file.write(json.dumps(dict(tag=tag,n=n,x=E,den=3,walks=R),separators=(',',':'))+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',nargs='*',type=int)
    parser.add_argument('--examples',action='store_true')
    args=parser.parse_args()
    if args.examples: check_examples()
    for n in args.n: corpus(n)
