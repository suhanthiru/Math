"""Find and independently refute a finite pair-assignment obstruction."""
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Assertions required')
V=range(7)
T=sorted(combinations(V,3),key=lambda x:x[::-1])
def parts(mask):return [t for k,t in enumerate(T) if (mask>>k)&1]
def refute(H,detail=False):
    # For each vertex v enumerate all possibilities for its incoming
    # complement: missing set and outgoing set are disjoint and independent.
    data=[]
    for v in V:
        links=[sum(1<<j for j in t if v!=j) for t in H if v in t]
        free=[u for u in range(128) if not(u>>v&1) and all(u&L!=L for L in links)]
        data.append([(u,w) for u in free for w in free if not(u&w)])
    depth=Counter()
    def ok(a,b,i,j):
        # state of j from i versus state of i from j
        f=lambda s,k: (1 if s[0]>>k&1 else 2 if s[1]>>k&1 else 3)
        x=f(a,j);y=f(b,i)
        return (x,y) in ((1,1),(2,3),(3,2))
    def search(dom):
        depth[7-len(dom)]+=1
        if not dom:return True
        i=min(dom,key=lambda v:len(dom[v]))
        for a in dom[i]:
            new={}
            for j,vs in dom.items():
                if i==j:continue
                new[j]=[b for b in vs if ok(a,b,i,j)]
                if not new[j]:break
            else:
                if search(new):return True
        return False
    res=not search(dict(enumerate(data)))
    if detail:print('profiles',list(map(len,data)),'states',sorted(depth.items()),'impossible',res)
    return res
def describe(mask):
    H=parts(mask)
    assert all(not set(combinations(q,3))<=set(H) for q in combinations(V,4))
    print(mask,len(H),' '.join(''.join(str(i+1) for i in t) for t in H))
    print('degrees', [sum(i in t for t in H) for i in V],'codegrees',sorted(sum(set(p)<=set(t) for t in H) for p in combinations(V,2)))
    if refute(H,True): print('minimal',all(not refute([t for t in H if t!=e]) for e in H))
if __name__=='__main__':
    if len(sys.argv)>1:
        for x in sys.argv[1:]:describe(int(x))
    else:
        Hs=[int(s.split()[0]) for s in Path('obstructions.tsv').read_text().splitlines()]
        for x in [min(Hs,key=int.bit_count),max(Hs,key=int.bit_count)]:describe(x)
        allbad=[int(line.split()[0]) for line,b in zip(Path('../../correia/hosts.txt').open(),Path('orientable.bin').read_bytes()) if not b]
        print('non-orientable',len(allbad),'minimal',len(Hs))
        describe(max(allbad,key=int.bit_count))
        print('validating every rejection')
        for h in allbad: assert refute(parts(h))
        print('All independently refuted.')
