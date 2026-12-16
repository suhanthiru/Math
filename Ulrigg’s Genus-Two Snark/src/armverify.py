"""Independent reconstruction of all recorded alternating arms and the two pentagons.
Only imports the polygon-based second verifier for graph6 unpacking.
"""
import json
from collections import Counter,defaultdict
from itertools import combinations, permutations
from verify import OUT, decode, require, read

def arcs(f):
    return list(zip(f,f[1:]+f[:1]))
def edge(a,b):return tuple(sorted((a,b)))

def walk_arm(code,i,j,sign):
    n,edges=decode(code)
    E=sorted(edges,key=lambda z:z[::-1])
    P,Q=E[i],E[j]
    require(i<j and len(set(P+Q))==4 and sign>>n==0)
    S=[[P[0]+1,Q[0]+1,P[1]+1,Q[1]+1]]+[[] for _ in range(n)]
    for k,(a,b) in enumerate(E):
        for u,v in [(a,b),(b,a)]:S[u+1].append(0 if k in (i,j) else v+1)
    for v in range(n):
        S[v+1].sort(reverse=bool((sign>>v)&1))
    # Invert each facial step: from dart i->j go back to prev_i(j)->i.
    prev={(v,c):(a,v) for v,row in enumerate(S) for a,c in arcs(row)}
    visits=defaultdict(list)
    f=0
    owner={}
    while prev:
        v0=v=next(iter(prev))
        while v in prev:
            a,b=v
            require(a not in visits[f])
            visits[f].append(a)
            owner[v]=f
            v=prev.pop(v)
        require(v==v0);f+=1
    pairs=[edge(c,owner[b,a]) for (a,b),c in owner.items() if a<b]
    require(f==len(pairs)-len(S) and len(set(pairs))==len(pairs))
    require(all(i!=j for i,j in pairs))
    rim=[owner[0,v] for v in S[0]]
    require(len(set(rim))==4)
    contacts=sum(edge(rim[j],rim[j+2]) in pairs for j in range(2))
    # A legal last added fan center has exactly three incident triangles
    # and both middle vertices of its link are off the square.
    fans=[]
    for j,x in enumerate(rim):
        if len(visits[x])==4:
            near=set()
            for i,k in pairs:
                if i==x:near.add(k)
                if k==x:near.add(i)
            require(len(near)==4)
            if len(near-set(rim))==2:fans.append(j)
    return S,contacts,fans

def disk_check(T,B):
    edgeuses=defaultdict(list)
    for j,t in enumerate(T):
        require(len(t)==len(set(t))==3)
        for a,b in arcs(t):edgeuses[edge(a,b)].append((j,a<b))
    rim={edge(*e) for e in arcs(B)}
    require(len(B)==len(rim)==len(set(B))==5)
    require(all(len(L)==2-(e in rim) for e,L in edgeuses.items()))
    require(rim<=edgeuses.keys())
    vertices=set(sum(T,[]))
    require(len(vertices)+len(T)+1==len(edgeuses))
    near=defaultdict(list)
    for e,L in edgeuses.items():
        if len(L)==2:
            (x,a),(y,b)=L
            for u,v in [(x,y),(y,x)]:near[u].append((v,a==b,e))
    def connected(ignore=None,local=None):
        use={j for j,t in enumerate(T) if local is None or local in t}
        start=min(use);signs={start:False};stack=[start]
        while stack:
            u=stack.pop()
            for v,b,e in near[u]:
                if e==ignore or (local is not None and local not in e):continue
                if v not in signs:
                    signs[v]=b^signs[u];stack.append(v)
                require(signs[v]==b^signs[u])
        return set(signs)==use
    require(connected() and all(connected(local=v) for v in vertices))
    chords=[]
    for e in combinations(sorted(B),2):
        if e in edgeuses and e not in rim:
            require(connected(e),'separating chord')
            chords.append(e)
    # Exact state elimination on shared edges with the five boundary colors fixed.
    # Track the full labeled counts. No color is fixed on any triangle.
    def search():
        todo=set(range(len(T)));states={():1};front=set()
        while todo:
            def score(i):
                return sum(v not in todo for v,_,_ in near[i])
            i=max(todo,key=score); todo.remove(i)
            row=[edge(*p) for p in arcs(T[i])]
            nxt=front.symmetric_difference(row)
            out=Counter()
            for vals,k in states.items():
                C=dict(zip(sorted(front),vals))
                for P in permutations((1,2,3)):
                    if not all(C.get(e,t)==t for e,t in zip(row,P)):continue
                    A=C|dict(zip(row,P))
                    out[tuple(A[e] for e in sorted(nxt))]+=k
            front=nxt;states=out
        require(front==rim)
        tally=Counter()
        for vals,k in states.items():
            C=dict(zip(sorted(rim),vals))
            d={}
            word=''.join(str(d.setdefault(C[edge(a,b)],len(d)+1)) for a,b in arcs(B))
            tally[word]+=k
        return tally
    return chords,search()

def main():
    examples=read('peel28.json')['examples']
    expected=defaultdict(int)
    report={}
    for n in (10,18,20,22,24,26,28):
        recs=(OUT/f'arms{n}.txt').read_text().splitlines()
        summary=Counter();centers=0
        seen=set()
        for r in recs:
            c,i,j,s=r.split()
            require((c,i,j) not in seen)
            seen.add((c,i,j))
            A,t,fans=walk_arm(c,int(i),int(j),int(s,16))
            summary[t]+=1;centers+=len(fans)
            for k,trial in examples.items():
                if c==trial['S'] and trial['marks']==[int(i),int(j)]:
                    require(A==trial['rotation'] and fans)
                    expected[k]+=1
        require(len(seen)==read(f'arms{n}.json')['maps'])
        require(centers*2==read(f'peel{n}.json')['counts'].get('R3_removals',0))
        require(not centers if n<=26 else centers==24)
        report[n]=dict(contacts=[summary[k] for k in range(3)],centers=centers)
    require(dict(expected)=={'R2':1,'R3':1})
    for k,exp in [('R2','03 04 12 14 23'),('R3','02 04 13 14 24 34')]:
        A=examples[k]
        chords,T=disk_check(A['faces'],A['boundary'])
        require(T=={w:6*v for w,v in A['words'].items()})
        pairs={' '.join(str(i) for i,c in enumerate(w) if w.count(c)==1).replace(' ','') for w in T}
        require(pairs==set(exp.split()))
        report[k]=dict(chords=chords,labeled_colorings=dict(T))
    (OUT/'armverify.json').write_text(json.dumps(report,indent=1)+'\n')
    print(report)
if __name__=='__main__':main()
