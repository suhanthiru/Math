"""Independent checks of the directed walk tables in sign_walks.py.

Derive each column of the system by truncating type strings from both
ends. In addition, form the actual walk counts of expanded ideals from
high-girth examples and check all rows against them.
"""
from collections import Counter
import gzip
import json
from pathlib import Path
from frames import frames, edges, pair, cycles
from sign_walks import make_rows, CERT, require

# There are seven letters. Either matching (1) or factor (0) edges can
# be used. Spell out local incidence counts without the generator.
OPTIONS = [
    ((0,()),(1,(0,1,2))),    # S0
    ((1,(6,)),(1,(0,1,2))), # S1
    ((2,(6,)),(1,(0,1,2))), # S2
    ((0,()),(1,(6,))),       # R0
    ((1,(6,)),(1,(6,))),     # R1
    ((2,(6,)),(1,(6,))),     # R2
    ((2,(1,2,4,5)),(1,(3,4,5)))  # N
]

def reverse_columns():
    def branches(w):
        for i,(m,V) in enumerate(OPTIONS[w[-1]]):
            remain=m-int(len(w)>1 and w[-2]==i)
            if remain>0:
                yield i,V,remain
    layer=[(v,) for v in range(7)]
    full=[]
    rows={}
    keys=set()
    for level in range(8):
        full.extend(layer)
        if level==7:
            break
        new=[]
        for w in layer:
            for i,V,d in branches(w):
                rows[w,i]=len(rows)
                for v in V:
                    a=w+(i,v)
                    new.append(a)
                    keys.add((min(a[:3],a[2::-1]),v//3))
        layer=new
    edge=sorted(keys)
    require(len(rows)==5615 and len(edge)==37,'equation counts')
    # Recompute contributions at both orientations. No matrix storage.
    files=json.loads(gzip.decompress(CERT.read_bytes()))
    for p in range(48,67):
        wts=files[str(p)]
        wt=dict(zip(edge,wts[len(rows):],strict=True))
        require(min(wt.values())>=0,'wrong sign')
        n=[20,p-10,p-10]
        by_group=[[],[],[]]
        for w in full:
            if w>w[::-1]:
                continue
            score=0
            for a in {w,w[::-1]}:
                if len(a)>1:
                    score+=wts[rows[a[:-2],a[-2]]]
                    f=min(a[:3],a[2::-1])
                    score+=(1+(f[0]==f[2]))*wt[f,a[-1]//3]
                if len(a)<15:
                    for i,_,d in branches(a):
                        score-=d*wts[rows[a,i]]
            if len(w)==3:
                score-=sum(c*wt.get((w,j),0) for j,c in enumerate(n))
            if len(w)==1:
                by_group[w[0]//3].append(score)
            else:
                require(score>=0,'bad column',p,w,score)
        require(sum(c*min(t) for c,t in zip(n,by_group))>0,'vertex lower bound',p)
    print('Reversed-column audit passed for all 19 sets of multipliers.')

def tests():
    # For each test take all source matching edges, add mixed edges whose
    # in-neighbors are already present, then close under all predecessors
    # starting with a different small set of mixed nodes.
    hits=Counter()
    total=0
    for prime in [31,47]:
        A=frames(prime)
        E=edges(A)
        data=json.loads(Path(f'certificates/frames_{prime}.json').read_text(encoding='ascii'))
        f=data['colorings'][0]
        coloring=dict(zip(E,f,strict=True))
        mate={u:next(v for v in A[u] if coloring[pair(u,v)]=='1') for u in range(len(A))}
        _,parts=cycles(A,[mate[i] for i in range(len(A))])
        pos={u for P in parts for u in P[::2]}
        neg=set(range(len(A)))-pos
        sources={u for u in pos if mate[u] in pos}
        mixed={u for u in pos if mate[u] in neg}
        k=len(sources)
        def close(S):
            q=list(S)
            for x in q:
                if x in mixed:
                    for y in A[mate[x]]:
                        if y not in S:
                            S.add(y)
                            q.append(y)
            return S
        for num in (0,1,7,len(mixed)):
            S=close(sources|set(sorted(mixed)[:num]))
            T=S|{mate[x] for x in S}
            p=len(T)//2
            letter={}
            graph={}
            for x in T:
                graph[x]=[(y,int(mate[x]==y)) for y in A[x] if y in T]
                if x in neg:
                    require(len(graph[x])==3,'closure')
                    v=6
                else:
                    v=(0 if x in sources else 3)+len(graph[x])-1
                letter[x]=v
                hits[v]+=1
            counts=Counter()
            def step(x,previous,w):
                if w<=w[::-1]:
                    counts[w]+=1
                if len(w)<15:
                    for y,label in graph[x]:
                        if y!=previous:
                            step(y,x,w+(label,letter[y]))
            for x in T:
                step(x,None,(letter[x],))
            words,eq,le,pop=make_rows(p,k)
            require(set(counts)<=set(words),'invalid walk')
            vals=[counts[w] for w in words]
            def value(row):
                return sum(vals[j]*a for j,a in row.items())
            require(all(value(row)==0 for row in eq),'extension')
            require(all(value(row)<=0 for row in le),'ball size')
            require([sum(vals[3*j: min(3*j+3,7)]) for j in range(3)]==list(pop),'groups')
            total+=sum(counts.values())
    require(len(hits)==7,'missing type')
    print('Eight concrete ideals passed.',total,'retained walks, letters',dict(sorted(hits.items())))

if __name__=='__main__':
    reverse_columns()
    tests()
