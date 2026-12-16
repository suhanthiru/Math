"""Independent slot enumeration for a full chain of balanced reference triples.
Run with Python 3.12 -I -B. The bit lists are produced by literal multiset
tests, independently of stationlinks.py. All arithmetic is integral.
"""
from itertools import combinations as choose, combinations_with_replacement as repeats, product
from functools import lru_cache as cache
from collections import Counter
@cache(None)
def setup(s):
    n=3*len(s)
    blocks=[range(3*i,3*i+3) for i in range(len(s))]
    arrows={(i,j) for i in range(n) for j in range(n) if (j-i-s[min(i//3,j//3)])%3==0}
    H=set()
    for t in repeats(range(n),3):
        edges=[(a,b) for a in range(3) for b in range(3) if a!=b and (t[a],t[b]) in arrows]
        if any(all(a!=k and b!=k for a,b in edges) for k in range(3)):continue
        if len(set(a for a,b in edges))!=len(edges):continue
        H.add(t)
    def T(*t):return tuple(sorted(t)) in H
    return n,blocks,H,T,arrows
def first(s):
    n,blocks,H,T,arrows=setup(s)
    inside=[]
    for W in blocks:
        data=[]
        for mask in range(64):
            L={a for j,a in enumerate(repeats(W,2)) if mask>>j&1}
            if sum(1+(i!=j) for i,j in L)!=5:continue
            if any(T(*t) and set(choose(t,2))<=L for t in repeats(W,3)):continue
            data.append(L)
        assert len(data)==3
        inside.append(data)
    def exts(L,a,b):
        result=[]
        for Z in choose(product(blocks[a],blocks[b]),5):
            M=L|set(Z)
            if any(sum(((min(i,j),max(i,j)) in M) for j in blocks[u])!=
                   2-int(any((j,j) in M and (j,i) in arrows for j in blocks[u]))
                   for u,v in ((a,b),(b,a)) for i in blocks[v]):continue
            if any(set(choose(t,2))<=M for t in H):continue
            result.append(set(Z))
        return result
    N=Counter(); K=Counter()
    for inn in product(*inside):
        A=set.union(*inn)
        for cols in product(*(exts(A,i,j) for i,j in choose(range(len(s)),2))):
            M=A.union(*cols)
            if any(set(choose(t,2))<=M for t in H):continue
            g=tuple(i%3 for i,j in sorted(M) if i==j)
            opts=[o for o in product(*blocks) if not any((i,j) in M for i,j in repeats(o,2))]
            for o in opts:
                N[g]+=1
                K[g,tuple(sorted(M))]+=1
                if s==(1,1):continue
                for j in range(n):
                    if all(((a,b) in M)==T(a,b,j) for a,b in repeats(range(n),2)):
                        assert all((j,a) in arrows for a in o) or all(a%3==j%3 for a in o)
                        break
                else:raise AssertionError((s,g,M))
    print('literal links',s,len(N),sum(N.values()),len(K))
    assert len(K)==len(N)==(9 if s==(1,1) else 3*len(s))
    assert set(N.values())=={2}
@cache(None)
def row(s,i,j):
    n,B,H,T,arrows=setup(s)
    ideal=tuple(sum(1<<(a%3) for a in block if T(i,j,a)) for block in B)
    def ok(U):
        return not any(T(i,x,y) and T(j,x,y) for x,y in repeats(U,2))
    options=[list(w for w in choose(W,h.bit_count()) if ok(w)) for W,h in zip(B,ideal)]
    assert all(len(q)==2 for q in options)
    choices=[]
    for x in product(*options):
        if ok(sum(x,())):
            choices.append(tuple(sum(1<<(a%3) for a in w) for w in x))
    assert ideal in choices
    return ideal,choices
def test():
    # Start with all alternating words of lengths through 11. Extract
    # projections (containing both chosen indices and any tested slot)
    # of length at most five, keeping the indicated separating witnesses.
    samples=set()
    for n in range(1,12):
        for i,j in repeats(range(n),2):
            F=set([i,j])
            if j==i and j<n-1:F.add(j+1)
            if j-i>=2:
                F.add(i+1)
                if (j-i)%2:F.add(j-1)
            what='last' if i==j==n-1 else 'same' if i==j else 'next' if j-i==1 else 'far'
            for t in range(n):
                S=sorted(F|{t})
                samples.add((tuple((-1)**l for l in S),S.index(i),S.index(j),S.index(t),what))
    cnt=Counter()
    for s,i,j,t,what in sorted(samples):
        for a,b in product(range(3),repeat=2):
            ideal,Q=row(s,i*3+a,j*3+b)
            allow=what=='last' or (what=='same' and a==b) or (what=='next' and a!=b)
            for Z in Q:
                changed=Z[i]!=ideal[i]
                assert allow or not changed
                expected=changed and (what!='next' or t<=i or (b-a-s[i])%3==0)
                assert (Z[t]!=ideal[t])==expected
                cnt[len(s)]+=1
    print('all projected stencils',len(samples),'completion choices',sorted(cnt.items()))
def balance():
    items=0
    for a in range(3):
        for b in range(3):
            s=(1,)
            M,Y=row(s,a,b)
            alt=next(c for c in Y if c!=M)
            h=a if a==b else b if (b-a)%3==1 else a
            assert alt[0]-(1<<h)==M[0]-(1<<((h+1)%3))
            items+=1
    for a,b,c in product(range(3),repeat=3):
        # cross tags equal 1 for an alternative completion. Verify the
        # no-isolate, no-outfork upper envelope of the no-D case.
        t=(a,b,c);P=list(choose(range(3),2))
        opts=[row((1,),t[i],t[j]) for i,j in P]
        for e in product(*(range(1+(t[i]!=t[j])) for i,j in P)):
            masks=[next(q[0] for q in Q if (q!=M)==bool(d)) for d,(M,Q) in zip(e,opts)]
            arrows=[]
            for d,(i,j) in zip(e,P):
                if t[i]!=t[j]:
                    arrows.append((i,j) if ((t[j]-t[i])%3==1)!=bool(d) else (j,i))
            accept=all(any(i in u for u in arrows) for i in range(3)) and len({i for i,j in arrows})==len(arrows)
            assert accept==(not (masks[0]&masks[1]&masks[2]))
            items+=1
    print('phase and orientation tests',items)
    checks=Counter()
    for n in range(2,9):
        s=tuple((-1)**i for i in range(n))
        for i,j in repeats(range(n),2):
            for a,b in product((1,2),repeat=2):
                m,Q=row(s,3*i+a,3*j+b)
                for Z in Q:
                    if Z==m:continue
                    gain=int(bool(Z[1]&4))-int(bool(m[1]&4))
                    if a==b==2:assert gain==1
                    if a!=b:assert gain>=0
                    checks[a,b,gain]+=1
    print('second core tests',sorted(checks.items()))
if __name__=='__main__':
    for s in [(1,1),(1,-1),(1,-1,1)]:first(s)
    test()
    balance()
