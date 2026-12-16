"""Exhaustive checks of the two four-port assembly rules on small inputs."""
from itertools import combinations,permutations
from pathlib import Path
from flows import analyze,flow,graph6,direct
import json,gzip

def require(ok,*arg):
    if not ok:raise ValueError(arg)

def catalogue(n):
    with gzip.open(f'data/tables/cub{n:02d}.g6.tsv.gz','rt',encoding='ascii') as z:
        for line in z:
            g,_,_,_,s,*_=line.split('\t')
            if s=='-':continue
            _,E=graph6(g)
            yield g,E,[bool((int(s,16)>>i)&1) for i in range(len(E))]

def copies(n,G,k):
    return [(a+t*n,b+t*n) for t in range(k) for a,b in G]

def test(n,E,W,record):
    require(len(E)==len(W)==3*n//2)
    D=analyze(n,E,cross=False)
    require(D[None] is not None and all((D[i] is not None)==w for i,w in enumerate(W)))
    if not record:
        # Do a second, incidence-only check including every suppression on
        # the first constructed graph at each order, for each rule.
        S=analyze(n,E)
        require(S==D)
        record.update(n=n,edges=E,black=[j for j,w in enumerate(W) if not w],
                      coloring=D[None],white={j:x for j,x in D.items() if j is not None and x})
    return len(W)

def cross(n):
    rows=blocks=cases=queries=0
    record={}
    for g,E,W in catalogue(n):
        rows+=1
        for e,(u,v) in enumerate(E):
            if W[e]:continue
            B=[j for j,(a,b) in enumerate(E) if u not in (a,b) and v not in (a,b)]
            lab={a:i for i,a in enumerate(sorted(set(range(n))-{u,v}))}
            ports=[i for t in (u,v) for i,f in enumerate(E) if t in f and i!=e]
            P=[lab[a] for i in ports for a in E[i] if a in lab]
            require(len(set(P))==4)
            H=copies(n-2,[(lab[E[j][0]],lab[E[j][1]]) for j in B],2)
            blocks+=1
            for r in permutations(range(4)):
                if r[0]//2!=r[1]//2:continue
                add=[(P[i],P[j]+n-2) for i,j in enumerate(r)]
                flags=[W[j] for j in B]*2+[W[ports[i]] and W[ports[j]] for i,j in enumerate(r)]
                queries+=test(2*(n-2),H+add,flags,record)
                cases+=1
    require(cases==8*blocks)
    return dict(n=n,rows=rows,blocks=blocks,assemblies=cases,queries=queries,example=record)

def paired(n):
    rows=pairs=blocks=queries=0;record={}
    for g,E,W in catalogue(n):
        rows+=1
        for j,k in combinations(range(len(E)),2):
            P=E[j]+E[k]
            if len(set(P))<4:continue
            pairs+=1
            B=[i for i in range(len(E)) if i not in (j,k)]
            base=[E[i] for i in B]
            insert=base+[(a,n+i//2) for i,a in enumerate(P)]+[(n,n+1)]
            if flow(n+2,insert) is not None:continue
            require(direct(n+2,insert) is None)
            blocks+=1
            H=copies(n,base,3)
            for t in range(3):
                for b in range(2):
                    H.append((t*n+P[b+2],(t+1)%3*n+P[b]))
            queries+=test(3*n,H,[W[i] for i in B]*3+[False]*6,record)
    return dict(n=n,rows=rows,pairs=pairs,assemblies=blocks,queries=queries,example=record)

def main():
    data={}
    for f,maximum in [(cross,12),(paired,10)]:
        results=[]
        for n in range(4,maximum+1,2):
            r=f(n)
            print(f.__name__,{s:z for s,z in r.items() if s!='example'},flush=True)
            results.append(r)
        data[f.__name__]=results
    Path('certificates/four_glue.json').write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')

if __name__=='__main__':main()
