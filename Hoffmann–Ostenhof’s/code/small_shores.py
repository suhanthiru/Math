"""Five-port reduction for shores with a small white vertex cover.

This generator uses no catalogue. In a potential small shore, color
four vertices as marks. Removal of any three leaves a forest. The
routine also tests every permitted state by matching enumeration.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import json
from black_trees import trees
from flows import flow,valid


def need(ok,*reason):
    if not ok:raise ValueError(reason)


def forests(k):
    # Nondecreasing lists of unrooted subcubic tree types, including K1.
    choices=[(1,[])]+[(len(T)+1,T) for T in trees(k)]
    def rec(least,r,parts,F):
        if r==k:
            yield F,parts
            return
        # The unmarked boundary is at most 5 + 3*4.
        if k+2*(len(parts)+1)>17:return
        for j in range(least,len(choices)):
            d,T=choices[j]
            if r+d>k:break
            yield from rec(j,r+d,parts+[range(r,r+d)],F+[(a+r,b+r)for a,b in T])
    yield from rec(0,0,[],[])


@lru_cache(None)
def configs():
    # Edges among marks and the four numbers of unmarked neighbors.
    pairs=list(combinations(range(4),2))
    result=set()
    for k in range(4):
        for H in combinations(pairs,k):
            if k==3 and len(set(x for e in H for x in e))<4:continue
            deg=Counter(x for e in H for x in e)
            for d in product([2,3],repeat=4):
                r=tuple(d[i]-deg[i]for i in range(4))
                if min(r)<0:continue
                def label(p):
                    h=tuple(sorted(tuple(sorted((p.index(a),p.index(b))))for a,b in H))
                    return tuple(r[i]for i in p),h
                result.add(min(map(label,permutations(range(4)))))
    return sorted(result)


def same(H,i,j):
    # A transposition of marked vertices preserving their induced graph.
    return all((tuple(sorted((a,i))) in H)==(tuple(sorted((a,j))) in H)
               for a in range(4) if a not in (i,j))


def generate(n):
    """Yield all completions, permitting duplicates."""
    k=n-4
    for F,parts in forests(k):
        rows=[0]*n
        for a,b in F:rows[a]|=1<<b;rows[b]|=1<<a
        missing=sum(max(0,2-x.bit_count())for x in rows[:k])
        if missing>12:continue
        # A mark can have at most one neighbor in any one component.
        options=[[]for _ in range(4)]
        for d in range(4):
            for sets in combinations(parts,d):
                for nb in product(*sets):
                    if all(rows[v].bit_count()<3 for v in nb):options[d].append(nb)
        for r,H in configs():
            if len(F)+len(H)+sum(r)!=(3*n-5)//2 or sum(r)<missing:continue
            if not all(options[ri] for ri in r):continue
            A=rows[:]
            for i,j in H:A[k+i]|=1<<(k+j);A[k+j]|=1<<(k+i)
            interchangeable=[i and r[i]==r[i-1] and r[i]>=2 and same(H,i,i-1)
                             for i in range(4)]
            def rec(i,last):
                if i==4:
                    if all(x.bit_count()>=2 for x in A[:k]):yield tuple(A)
                    return
                u=k+i
                # Interchangeable marks with two or more neighbors have
                # different neighbor lists (otherwise a square). Sort them.
                start=last+1 if interchangeable[i] else 0
                # Reject new triangles, squares and overfull vertices.
                avoid=A[u]
                for v in range(n):
                    if A[u]>>v&1:avoid|=A[v]
                for j in range(start,len(options[r[i]])):
                    t=options[r[i]][j]
                    if any(A[x].bit_count()==3 or A[x]&avoid for x in t):continue
                    if any(A[x]&A[y] for x,y in combinations(t,2)):continue
                    for x in t:A[u]|=1<<x;A[x]|=1<<u
                    yield from rec(i+1,j)
                    for x in t:A[u]^=1<<x;A[x]^=1<<u
            yield from rec(0,-1)


def code(A):
    """Relabel only. Equal returned edge lists certify isomorphism.
    Use individualization and color refinement to limit duplicates.
    """
    adj=[[i for i in range(len(A)) if m>>i&1]for m in A]
    def rec(c):
        while True:
            patterns=[(c[v],tuple(sorted(c[x]for x in nb)))for v,nb in enumerate(adj)]
            table={p:j for j,p in enumerate(sorted(set(patterns)))}
            d=[table[p]for p in patterns]
            if d==c:break
            c=d
        if len(table)==len(A):
            return tuple(sorted((c[i],c[j])for i,t in enumerate(adj)for j in t if c[i]<c[j]))
        cnt=Counter(c)
        m=min((s,z)for z,s in cnt.items()if s>1)[1]
        return min(rec(c[:i]+[len(table)]+c[i+1:])for i,t in enumerate(c) if t==m)
    return rec([u.bit_count()-2 for u in A])

def shape(n,E):
    M=[0]*n
    for u,v in E:M[u]|=1<<v;M[v]|=1<<u
    ports=[u for u in range(n)if M[u].bit_count()==2]
    need(len(ports)==5 and all(t.bit_count() in [2,3]for t in M))
    for u,t in enumerate(M):
        for v in range(u):
            c=(M[v]&t).bit_count()
            need(c<(1 if t>>v&1 else 2),'short cycle')
    return M,ports

def cuts_ok(n,M):
    boundary=[0]*(1<<n)
    for i in range(1,1<<n):
        u=(i&-i).bit_length()-1
        boundary[i]=boundary[i^(1<<u)]+3-2*(i&M[u]).bit_count()
        if boundary[i]<5 and i.bit_count()>=3:return False
    return True


def matching_state(n,E,P,i,j):
    """Color 1 covers the three other ports. Enumerate possible
    matching completions. All complementary cycles must be even."""
    remaining=(1<<n)-1
    for t,v in enumerate(P):
        if t!=i and t!=j:remaining^=1<<v
    masks=[(1<<x)|(1<<y)for x,y in E]
    def extend(left,used):
        if not left:
            # The component from P[i] through P[j] is a path. The
            # other components must have even order, and this one odd.
            unseen=(1<<n)-1
            while unseen:
                S=unseen&-unseen
                while True:
                    prev=S
                    for e,m in enumerate(masks):
                        if e not in used and m&S:S|=m
                    if S==prev:break
                a=(S>>P[i])&1;b=(S>>P[j])&1
                if a!=b or S.bit_count()%2!=a:return False
                unseen^=S
            return True
        v=left&-left
        for e,m in enumerate(masks):
            if m&v and left&m==m and extend(left^m,used|{e}):return True
        return False
    return extend(remaining,set())


def test_types(n,E,P):
    T={}
    for i,j in combinations(range(5),2):
        p=[1]*5;p[i]=2;p[j]=3
        f=flow(n,E,None,zip(P,p))
        need((f is not None)==matching_state(n,E,P,i,j),'factor cross-check')
        if f is not None:
            need(valid(n,E,f,None,zip(P,p)))
            T[i,j]=''.join(map(str,f))
    return T


def required(T,e):
    a,b=e
    def yes(i,j):return tuple(sorted((i,j))) in T
    for u in range(5):
        if yes(a,u) and yes(b,u):return 2
    for u,v in permutations(sorted(set(range(5))-{a,b}),2):
        if yes(a,u) and yes(u,v) and yes(v,b):return 3
    return 5


def inspect(n):
    reps=Counter(code(A) for A in generate(n))
    rows=[];freq=Counter()
    for E in sorted(reps):
        M,P=shape(n,E)
        if not cuts_ok(n,M):continue
        T=test_types(n,E,P)
        cost=max((required(T,e)for e in T),default=0)
        need(cost<=(2 if n<=9 else 3),'uncapped type',n,E,T)
        freq[cost]+=1
        rows.append([E,P,[[i,j,w]for (i,j),w in T.items()]])
    result=[n,sum(reps.values()),len(reps),len(rows),freq[2],freq[3]]
    print(*result,flush=True)
    return result,rows


# Triples (deficit, lower order, upper order) in the text.
INTERVALS=[(4,14,247),(8,8,15),(14,15,21),(17,19,49),(24,34,200),(27,41,190)]

def bounds():
    def gap(s,k):
        u=3*(s-k);v=3*s-k
        need(v>0 and u>=0)
        a=0
        for j in range(7):
            r=j*u//v
            a+=2**(r+1)*((1-r)*v+j*u)
        return a-s*v
    R=[]
    for d,a,b in INTERVALS:
        g=min(gap(i,d)for i in range(a,b+1))
        need(g>0)
        R.append([d,a,b,g])
    print('Moore intervals',R,flush=True)
    return R


def main():
    cert={'intervals':bounds(),'orders':[]}
    print('n completions distinct pass_cut triangles some_squares',flush=True)
    for n in range(7,16,2):
        cert['orders'].append(inspect(n))
    raw=(json.dumps(cert,separators=(',',':'))+'\n').encode('ascii')
    Path('certificates/small_shores.json.gz').write_bytes(gzip.compress(raw,mtime=0))


if __name__=='__main__':main()
