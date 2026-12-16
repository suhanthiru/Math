"""Independent exact cut computations. Replay from the recorded graph6 rows."""
from itertools import permutations, product
from collections import Counter
import gzip,json
from pathlib import Path
from flows import flow, valid, direct, analyze, boundary, smooth, cap, graph6

def check(p,*why):
    if not p: raise ValueError(why)

def enumerate_cuts(n,E):
    # In a connected bridgeless graph both shores of a cut of size <=3 are connected.
    for mask in range(1,1<<n,2):
        if not 2<=mask.bit_count()<=n-2:continue
        cut=tuple(i for i,(u,v) in enumerate(E) if ((mask>>u)^(mask>>v))&1)
        if len(cut) in (2,3):
            S={i for i in range(n) if (mask>>i)&1}
            if all(sum(u in X and v in X for u,v in E)>=len(X)
                   for X in (S,set(range(n))-S)):
                yield S,cut

def possible(k,hole):
    # Pure parity prediction, independent of the flow routine.
    if hole is None:
        if k==2:return {'11','22','33'}
        return {''.join(x) for x in permutations('123')}
    if k==2:return set()
    return {x*hole+'0'+x*(2-hole) for x in '123'}

def check_cut(n,E,sol,S,cut):
    k=len(cut)
    shores=(S,set(range(n))-S)
    record={'n':n,'edges':E,'cut':cut,'shores':[]}
    results=[]
    for X in shores:
        N,F,loc=cap(n,E,X,cut)
        good=analyze(N,F)
        check(good[None] is not None,'cap uncolorable')
        states={}
        trace={}
        for j in [None,*range(len(E))]:
            inner,res=boundary(n,E,X,cut,j)
            # The deletion is local, in a cut port, or elsewhere.
            hj=loc.index(j) if j is not None and j in loc else None
            target=possible(k,cut.index(j) if j in cut else None)
            if hj is not None and good[hj] is None:target=set()
            check(set(res)==target,n,E,X,cut,j,res,target)
            states[j]=set(res)
            if j is None or j in inner or j in cut:
                trace['base' if j is None else str(j)]=res
        record['shores'].append({'vertices':sorted(X),'internal_edge_order':inner,
                      'cap_edges':F,'cap_to_original':loc,'states_to_witnesses':trace})
        results.append(states)
    for j,t in sol.items():
        check(bool(results[0][j]&results[1][j])==(t is not None),'pasting',n,E,S,j)
    record['white']=[i for i in range(len(E)) if sol[i] is not None]
    return record

def multis(n,loops=False):
    """Labeled degree-3 multigraphs by filling the upper triangle.

    By default exclude all loops. With loops=True require at least one.
    """
    def gen(u,deg,E):
        if u==n:
            yield E
            return
        def row(v,d,F):
            if d[u]==0: yield from gen(u+1,d,F);return
            if v==n:return
            for a in range(min(d[u],d[v])+1):
                t=d.copy();t[u]-=a;t[v]-=a
                yield from row(v+1,t,F+[(u,v)]*a)
        yield from row(u+1,deg,E)
    if not loops:
        yield from gen(0,[3]*n,[])
    else:
        for mask in range(1,1<<n):
            yield from gen(0,[1 if mask>>u&1 else 3 for u in range(n)],
                           [(u,u) for u in range(n) if mask>>u&1])

def special():
    # Deliberate edge cases. The triple edge becomes a pure cycle after a deletion.
    tri=[(0,1)]*3
    check(all(analyze(2,tri).values()) and smooth(2,tri,1)==[],'triple')
    K=[(i,j) for j in range(4) for i in range(j)]
    check(all(analyze(4,K).values()) and len(smooth(4,K,0))==3,'K4')
    # The two connectors between doubled pairs lie in a 2-cut.
    H=[(0,1),(0,1),(2,3),(2,3),(0,2),(1,3)]
    s=analyze(4,H)
    check(s[4] is None and s[5] is None and all(s[i] for i in range(4)),'2-cut')
    check(any(a==b for a,b in smooth(4,H,4)),'expected loop after smoothing')
    # A loop in the input forces its remaining incident edge to zero.
    loops=[(0,0),(0,1),(1,1)]
    check(flow(2,loops) is None and direct(2,loops) is None,'input loops')
    check(valid(2,loops,flow(2,loops,1),1),'degree-two loops after deletion')
    check(all(analyze(4,tri+[(2,3)]*3).values()),'disconnected dipoles')
    for n,looped in product((2,4,6),(False,True)):
        stats=Counter()
        for E in multis(n,looped):
            x=analyze(n,E)
            stats['graphs']+=1;stats['tests']+=len(x)
            stats['colorable']+=int(x[None] is not None)
            if looped:check(x[None] is None,'loop admits initial flow',E)
            if n<=4:
                for j,t in x.items():
                    trial=any(valid(n,E,z,j) for z in
                        product(*[(0,) if i==j else (1,2,3) for i in range(len(E))]))
                    check(trial==(t is not None),'brute force',E,j)
        print('labeled multigraphs',n,'loops' if looped else 'loopless',dict(stats),flush=True)

def main():
    special()
    reps={};counts=Counter()
    for n in range(4,13,2):
        with gzip.open(f'data/tables/cub{n:02d}.g6.tsv.gz','rt') as f:
            for line in f:
                g,b,d,x,s,w,k,*wits=line.strip().split('\t')
                N,E=graph6(g)
                sol=analyze(N,E)
                check(n==N and (x=='-')==(sol[None] is None),g)
                counts['initial']+=1
                counts['all_deletions']+=len(E)
                if x=='-':continue
                check(valid(n,E,list(map(int,x))),'flow',g)
                white=[i for i in range(len(E)) if sol[i] is not None]
                check(sum(1<<i for i in white)==int(s,16),'mask',g)
                for j,y in zip(white,wits,strict=True):
                    check(valid(n,E,list(map(int,y)),j),'witness',g,j)
                for S,cut in enumerate_cuts(n,E):
                    r=check_cut(n,E,sol,S,cut)
                    counts[f'cyclic_{len(cut)}_cuts']+=1
                    counts['shore_deletion_queries']+=2*(len(E)+1)
                    label=(len(cut),sum(j in white for j in cut),
                           any(j not in white and j not in cut for j in range(len(E))))
                    reps.setdefault(label,r)
        print('through',n,dict(counts),flush=True)
    out={'case_'+str(i):t for i,t in enumerate(reps.values())}
    Path('certificates/boundaries.json').write_bytes((json.dumps(out,indent=2)+'\n').encode('ascii'))
    print('classes (cut size, white ports, some black internal edge)',list(reps))
if __name__=='__main__':main()
