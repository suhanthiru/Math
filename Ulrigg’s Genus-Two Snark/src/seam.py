"""Check the six obstructions in the annulus table from bare cubic graphs.

No imports from cuts.py or hex_disk.py. Only the triangular adjacency data
are needed for the five-terminal side of the small configurations.
"""
from itertools import combinations, permutations, product
from collections import Counter
import json
from maps import check,OUT

def frozen(words):
    # Singleton indices in a five-end word, no normal form for its colors.
    colors=[1,2,3]
    return {''.join(str(i) for i,c in enumerate(w) if w.count(c)==1) for w in words}

def compute(tris):
    used={}
    for j,t in enumerate(tris):
        for e in combinations(sorted(t),2):
            used.setdefault(e,[]).append(j)
    n=len(tris)
    outside=[used[tuple(sorted((i,(i+1)%6)))][0] for i in range(6)]
    edges=[tuple(v) for v in used.values() if len(v)==2]
    edges.extend((n,outside[i]) for i in (1,4))
    ends=[outside[i] for i in (0,2,3,5)]+[n]
    edges.extend((u,n+j+1) for j,u in enumerate(ends))
    inc=[[i for i,e in enumerate(edges) if t in e] for t in range(n+1)]
    check(all(len(z)==3 for z in inc))
    assign={}
    def choose(remaining):
        if not remaining:
            yield tuple(assign[k] for k in range(len(edges)-5,len(edges)))
            return
        v=min(remaining,key=lambda v:sum(e not in assign for e in inc[v]))
        row=inc[v]
        for seq in permutations((1,2,3)):
            if not all(assign.get(e,c)==c for e,c in zip(row,seq)):continue
            fresh=set(row)-set(assign)
            assign.update(zip(row,seq))
            yield from choose(remaining-{v})
            for j in fresh:del assign[j]
    return frozen(choose(set(range(n+1))))

def survivors(M):
    allpairs={''.join(ab) for ab in combinations('01234',2)}
    E=sorted(allpairs-M)
    free=set()
    for b in product((0,1),repeat=len(E)):
        active=[e for e,x in zip(E,b) if x]
        if 1 not in Counter(''.join(active)).values():free.update(active)
    return free

def ears():
    # R positions wb,ba,aw ; w'd,dc,cw'. The colors of ba and dc
    # enter the split vertex x. The order here is only cyclic within each ring.
    signs=[0,5,3,2]
    allwords=list(product((1,2,3),repeat=6))
    for i,e in enumerate(signs):
        U={1,4,e}
        check(len(U&{0,1,2}) in (1,2))
        V=set(range(6))-U
        for w in allwords:
            h=w[1]^w[4]
            if w[0]^w[1]^w[2]^w[3]^w[4]^w[5]:continue
            trial=all({w[j] for j in row}=={1,2,3} for row in [U,V])
            check(trial==(w[e]==h))
    # In I4 no deletion of two edges separates two terminals from two.
    edges=[(v,(v+1)%8) for v in range(8)]+[(1,5),(3,7)]
    for s in product((0,1),repeat=8):
        if sum(s[::2])==2:
            check(sum(s[i]!=s[j] for i,j in edges)>=3)

def main():
    ears()
    doc=json.loads((OUT/'hex_disk.json').read_text())
    results={}
    for row in doc['shapes']:
        if not row['viable']:continue
        M=compute(row['triangles'])
        check(M==set(row['projection'].split()))
        C=survivors(M)
        check(C==set(row['remaining'].split()))
        fail=[i for i in range(4) if all(set(e)&{str(i),'4'} for e in C)]
        if fail:results[row['shape']]=fail
    check(results=={'04':[2],'35':[3],'13':[0],'02':[1],
                    'double14':[0,2],'double25':[1,3]})
    (OUT/'seam.json').write_text(json.dumps(results,indent=1)+'\n')
    print('Checked the 13 small cubic sides and all equalities. Impossible positions:',results)

if __name__=='__main__':main()
