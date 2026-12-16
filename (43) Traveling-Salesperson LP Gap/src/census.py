"""Independently compare quartic census against nauty-genquarticg output.
All small sides of nontrivial cuts are implicitly covered by the Gray walk.
Requires igraph 1.0 for fast lookup. Each lookup checks an actual isomorphism.
"""
import sys, argparse, json, time, subprocess, hashlib, shutil
from pathlib import Path
import igraph as ig
from check_local import must, proper_cuts, graph, tuples


def graph6(line,n):
    z=line.strip()
    must(z[0]-63==n and n<63 and len(z)==1+(n*(n-1)//2+5)//6)
    g=iter((w-63)>>b&1 for w in z[1:] for b in range(5,-1,-1))
    edges=[(i,j) for j in range(1,n) for i in range(j) if next(g)]
    must(not any(g),'padding')
    return sorted(edges)


def label(E,n):
    p=ig.Graph(n,E).canonical_permutation()
    inv=[None]*n
    for i,j in enumerate(p):inv[j]=i
    return tuple(sorted(min(inv[a],inv[b])*n+max(inv[a],inv[b]) for a,b in E)),p


def compare(n,gen):
    t=time.perf_counter()
    f=Path(f'.work/q{n}.g6')
    if gen:subprocess.run([gen,'-cg',str(n),str(f)],check=True)
    table={}
    with open(f'data/prime{n}.jsonl') as src:
        for line in src:
            E=tuples(line)
            graph(n,E)
            k,p=label(E,n)
            must(k not in table,'duplicate label')
            table[k]=E,p
    num=kept=0
    with f.open('rb') as inp:
        for line in inp:
            num+=1
            E=graph6(line,n)
            stars=graph(n,E)
            if not proper_cuts(n,stars):continue
            kept+=1
            k,q=label(E,n)
            D,p=table.pop(k)
            perm=[p[q.index(i)] for i in range(n)]
            must(sorted(perm)==list(range(n)) and
                 {tuple(sorted((perm[u],perm[v]))) for u,v in E}==set(D),'map')
    must(not table,'unused input')
    print('CENSUS',n,num,kept,'bijection OK',round(time.perf_counter()-t,2),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int,nargs='+')
    parser.add_argument('--generator',help='path to genquarticg or nauty-genquarticg. Omit to read .work/qN.g6')
    args=parser.parse_args()
    for n in args.n: compare(n,args.generator)
