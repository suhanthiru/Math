"""A separate characterization and certificate format based on perfect matchings.

Each matching is given once. Its complement F is a 2-factor.
A matching edge e is certified by F exactly when the odd components of F
are the components meeting an odd number of ends of e.
"""
import gzip
from collections import Counter
from pathlib import Path
import json
from flows import graph6,flow,valid

def factors(n,E):
    adj=[[] for _ in range(n)]
    for i,(u,v) in enumerate(E):
        if u==v:raise ValueError('loop')
        adj[u].append((v,i));adj[v].append((u,i))
    def visit(rest,M):
        if not rest:
            component=[None]*n
            comps=[]
            for v in range(n):
                if component[v] is not None:continue
                cyc=[v];component[v]=len(comps)
                for u in cyc:
                    for w,i in adj[u]:
                        if i not in M and component[w] is None:
                            component[w]=len(comps);cyc.append(w)
                comps.append(cyc)
            odds={i for i,S in enumerate(comps) if len(S)%2}
            valid_edges=[]
            for i in sorted(M):
                u,v=E[i]
                if {component[u]}^{component[v]}==odds:
                    valid_edges.append(i)
            yield sorted(M),comps,valid_edges
            return
        u=(rest&-rest).bit_length()-1
        for v,i in adj[u]:
            if rest>>v&1:yield from visit(rest^(1<<u)^(1<<v),M|{i})
    yield from visit((1<<n)-1,set())

def inspect(n,E):
    even=[]; odd=set(); chord=set(); ordinary=set()
    for M,C,I in factors(n,E):
        if all(len(c)%2==0 for c in C):
            even.append((M,C));chord.update(I)
        else:odd.update(I)
        for j in M:
            u,v=E[j]
            if any(u in s and v in s for s in C):ordinary.add(j)
    return even,chord,odd,ordinary

def certify(g,j=None):
    n,E=graph6(g)
    even,chord,odd,ordinary=inspect(n,E)
    if not even:raise ValueError(g)
    if j is None:j=min(odd-chord)
    base=flow(n,E);after=flow(n,E,j)
    if not(valid(n,E,base) and valid(n,E,after,j)):raise ValueError('flow')
    return {'graph6':g,'edges':E,'initial':base,'edge':j,'after':after,
            'chord_of_even_factor':sorted(chord),'chord_of_any_factor':sorted(ordinary),
            'joins_both_odd_cycles':sorted(odd),
            'all_matchings':[{'M':M,'component_vertices':C,'eligible':I} for M,C,I in factors(n,E)]}

def main():
    seen=set()
    for n in range(4,15,2):
        stats=Counter()
        with gzip.open(f'data/tables/cub{n:02d}.g6.tsv.gz','rt') as inp:
            for row in inp:
                g,b,d,x,mask,*_=row.split()
                N,E=graph6(g)
                even,chord,odd,ordinary=inspect(n,E)
                stats['all']+=1
                if bool(even)!=(x!='-'):raise ValueError(g)
                if not even:continue
                stats['colorable']+=1
                if sum(1<<i for i in chord|odd)!=int(mask,16):raise ValueError(g)
                stats['white_but_no_even_chord']+=len(odd-chord)
                stats['white_but_no_chord']+=len(odd-ordinary)
                for label,I in [('even',odd-chord),('any',odd-ordinary)]:
                    if I and label not in seen:
                        seen.add(label)
                        C=certify(g,min(I))
                        print('first exception',label,g,min(I),C['edges'][min(I)],flush=True)
                        Path(f'certificates/missing_{label}_chord.json').write_bytes(
                            (json.dumps(C,indent=1)+'\n').encode('ascii'))
        print(n,dict(stats),flush=True)
if __name__=='__main__':main()
