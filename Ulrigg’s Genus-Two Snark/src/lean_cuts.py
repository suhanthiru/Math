"""An independent translation of the finite disk cases to closed Lean propositions.
Dissections via compatible subsets of chords. All color counts use unordered
partitions into up to three blocks, then lexicographic first-label normalization.
"""
from functools import lru_cache
from itertools import product,permutations,combinations
from maps import ROOT,check
import json
from pathlib import Path

def canonical(w):
    return min(tuple(p[i-1] for i in w) for p in permutations((1,2,3)))

def states(n):
    return sorted({canonical(w) for w in product((1,2,3),repeat=n)
                   if all(w.count(c)%2==n%2 for c in (1,2,3))})

def crossing(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b

def cells(n):
    # A subset of corners bounds a region iff its polygon edges are
    # present and none of its proper diagonals occurs.
    def polygon(v):
        return {tuple(sorted((x,y))) for x,y in zip(v,v[1:]+v[:1])}
    rim=polygon(tuple(range(n)))
    ds=sorted(set(combinations(range(n),2))-rim)
    for r in range(n-2):
        for D in combinations(ds,r):
            if any(crossing(x,y) for x,y in combinations(D,2)):
                continue
            E=rim|set(D);regions=[]
            for k in range(3,n+1):
                for Q in combinations(range(n),k):
                    if E.intersection(combinations(Q,2))==polygon(Q):
                        regions.append(Q)
            check(len(regions)==r+1)
            yield D,regions

def vertex(w):
    a=[0]
    for i in w[:-1]:
        a.append(a[-1]^i)
    check(a[-1]==w[-1])
    return tuple(a)

def caps(n):
    X=states(n)
    V=list(map(vertex,X))
    tests=[]
    for ds,Q in cells(n):
        tests.append(sum(1<<i for i,v in enumerate(V)
            if all(v[a]!=v[b] for a,b in ds) and all(len({v[a] for a in q})<=3 for q in Q)))
    if n==6:
        for j in [2,4]:
            tests.append(sum(1<<i for i,v in enumerate(V) if v[j]==v[0] and v[0]!=v[6-j]))
    if n==5:
        for i in range(5):
            tests.append(sum(1<<j for j,w in enumerate(X) if w[i]==w[i-1]))
    check(len(tests)==(47 if n==6 else 16))
    check(0 not in tests)
    return sorted(tests)

@lru_cache(None)
def matchings(ends):
    def pairs(p):
        return tuple(tuple(sorted(z)) for z in zip(p[0::2],p[1::2]))
    ans={M for p in permutations(ends) if (M:=pairs(p))==tuple(sorted(M)) and
          not any(crossing(a,b) for a,b in combinations(M,2))}
    return ans or {()}

def kempe(n):
    X=states(n)
    rules=[]
    for i,w in enumerate(X):
        for keep in [1,2,3]:
            ports=tuple(j for j,c in enumerate(w) if c!=keep)
            choices=set()
            for M in matchings(ports):
                # At most three paths. Flipping the complementary set of
                # paths is equivalent by a global interchange of two colors.
                words={canonical([x^keep if j in ab else x for j,x in enumerate(w)])
                       for ab in M}
                choices.add(sum(1<<X.index(v) for v in words if v!=w))
            if 0 not in choices:
                check(choices)
                rules.append((i,sorted(choices)))
    return rules

def projected(w,side):
    if w[1]==w[4]:
        return None
    p=(w[0],w[2],w[3],w[5])
    if side:
        p=p[-1:]+p[:-1]
    return canonical(p+(w[1]^w[4],))

def expression(terms,op='&&'):
    if len(terms)==1:
        return terms[0]
    k=len(terms)//2
    sep=('\n    ' if len(terms)>4 else ' ')
    return '('+expression(terms[:k],op)+f' {op}'+sep+expression(terms[k:],op)+')'

def hit(x,m):
    return f'(({x} &&& {m}) != 0)'

def hasall(x,m):
    return f'(({x} &&& {m}) == {m})'

def allowed(n,tests,kp):
    terms=[hit('x',k) for k in tests]
    if kp:
        for i,c in kempe(n):
            terms.append(f'(((x &&& {1<<i}) == 0) || '+expression([hasall('x',m) for m in c],'||')+')')
    if n==5:
        terms.extend(toroid())
    return expression(terms)

def toroid():
    W=states(5)
    result=['x != 0']
    for i,w in enumerate(W):
        for j,c in enumerate(w):
            if w.count(c)==1:
                mask=sum(1<<k for k,t in enumerate(W) if k!=i and t.count(t[j])==1)
                result.append(f'(((x &&& {1<<i}) == 0) || {hit("x",mask)})')
    return result

def match():
    Q=states(5);X=states(6)
    def ready(v,d,x):
        mask=sum(1<<i for i,w in enumerate(X) if projected(w,d)==v)
        return hit(x,mask)
    return expression(['('+ready(v,False,'x')+' && '+ready(v,True,'y')+')' for v in Q],'||')

def mk6():
    yield '/- Each bit of a mask indicates a possible six-letter word. -/'
    for i,w in enumerate(states(6)):
        yield f'-- {i:2d}  '+''.join(map(str,w))
    yield 'def disk (x : BitVec 31) : Bool :=\n    '+allowed(6,caps(6),True)
    yield 'def meet (x y : BitVec 31) : Bool :=\n    '+match()
    yield '''
theorem joint (x y : BitVec 31) (hx : disk x = true) (hy : disk y = true) :
    meet x y = true := by
  unfold disk at hx hy
  unfold meet
  bv_decide
#print axioms joint
'''

def project_pair(w):
    return tuple(i for i,c in enumerate(w) if w.count(c)==1)

def bitset(s):
    return sum(1<<states(5).index(canonical(w)) for w in s)

def fan(w,i,r):
    t=w[i:]+w[:i]
    result=[]
    for v in (1,2,3):
        p=v
        for a in t[:r]:
            p^=a
            if p==0:
                break
        if p:
            result.append(canonical((v,p)+t[r:]))
    return result

def mk5():
    W=states(5)
    yield '/- Bit indices for the 5-rim. -/'
    for i,w in enumerate(W):
        yield f'-- {i:2d}  '+''.join(map(str,w))+'  pair '+''.join(map(str,project_pair(w)))
    yield 'def pent (x : BitVec 10) : Bool :=\n    '+allowed(5,caps(5),False)
    yield 'def planar (x : BitVec 10) : Bool :=\n    '+allowed(5,caps(5),True)
    yield 'def abstractPole (x : BitVec 10) : Bool :=\n    '+expression(toroid())
    first=[];second=[];line=[]
    for s in range(5):
        for d in [-1,1]:
            U=lambda w:tuple(w[(s+d*i)%5] for i in range(5))
            # Compute the target boundary sets directly from the fan recurrences.
            def has(w,i,j):
                return set(fan(w,i,j))
            L2={w for w in W if has(w,1,3)<={(1,1,1,1),(1,2,1,2)}}
            R3={w for w in W if has(w,3,3)<={(1,1,2,2),(1,2,2,1)}}
            L3={w for w in W if has(w,0,2)<=L2}
            R2={w for w in W if has(w,0,2)<=R3}
            check((len(L2),len(R2),len(L3),len(R3))==(5,5,4,6))
            for A,B in [(L2,R2),(L3,R3)]:
                a,b=bitset(map(U,A)),bitset(map(U,B))
                check(a^b==1023)
                line.extend([(a,b),(b,a)])
    tests=sorted(set(line))
    check(len(tests)==20)
    yield 'def listed (x y : BitVec 10) : Bool :=\n    '+expression([f'((x == {a}) && (y == {b}))' for a,b in tests],'||')
    wheel=bitset([w for w in W if len(set(vertex(w)))<4])
    yield f'''
theorem twoTypes (x y : BitVec 10) (hx : pent x = true) (hy : pent y = true)
    (hd : x &&& y = 0) : listed x y = true := by
  unfold pent at hx hy
  unfold listed
  bv_decide

theorem diskFive (x y : BitVec 10) (hx : planar x = true) (hy : abstractPole y = true)
    (hd : x &&& y = 0) : x = {wheel} ∧ y = {1023-wheel} := by
  unfold planar at hx
  unfold abstractPole at hy
  bv_decide
#print axioms twoTypes
#print axioms diskFive
'''

def mkopen():
    X=states(6); I=states(5)
    T=[]
    # Cap the hexagon, either without identifications or by first folding an arc.
    for ds,Q in cells(6):
        T.append(sum(1<<i for i,v in enumerate(map(vertex,X))
            if all(v[a]!=v[b] for a,b in ds) and all(len({v[a] for a in q})<=3 for q in Q)))
    # For the 3+3 fold there is no choice. For 2+4 the remaining
    # quadrilateral has two triangulations and the four-wheel.
    for i in range(6):
        def ok(v,k):
            a,b,c,d,e,f=v[i:]+v[:i]
            return a==c and [a!=e,d!=f,len({a,d,e,f})<4][k]
        for k in range(3):
            T.append(sum(1<<j for j,v in enumerate(map(vertex,X)) if ok(v,k)))
        if i<3:
            T.append(sum(1<<j for j,v in enumerate(map(vertex,X)) if v[i]==v[i+3]))
    check(len(T)==66)
    yield 'def chordless (x : BitVec 31) : Bool :=\n    '+allowed(6,T,True)
    yield 'def overlap (x : BitVec 31) (y : BitVec 10) : Bool :=\n    '+expression(
        ['('+hit('x',sum(1<<j for j,w in enumerate(X) if projected(w,False)==v))+
         ' && '+hit('y',1<<i)+')' for i,v in enumerate(I)],'||')
    disks=[]
    for s in [None,1,2]:
        def extends(v):
            if s is None:
                return len(set(v))<4
            r=v[s:]+v[:s]
            return any(i!=j and i not in r[:4] and j not in r[3:]+r[:1]
                       for i in range(4) for j in range(4))
        mask=sum(1<<i for i,w in enumerate(X) if extends(vertex(w)))
        disks.append(mask)
    yield f'''
theorem oneSmallDisk (x : BitVec 31) (y : BitVec 10)
    (hx : chordless x = true) (hy : abstractPole y = true)
    (hd : overlap x y = false) :
    overlap {disks[0]} y = false ∨ overlap {disks[1]} y = false ∨ overlap {disks[2]} y = false := by
  unfold chordless at hx
  unfold abstractPole at hy
  unfold overlap at hd ⊢
  bv_decide
#print axioms oneSmallDisk
'''

if __name__=='__main__':
    out='''import Std.Tactic.BVDecide
/- Generated by src/lean_cuts.py. No result of the search in cuts.py is read. -/
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
namespace Disk
'''
    out+='\n'.join([*mk6(), *mk5(), *mkopen()])+'\nend Disk\n'
    (ROOT/'lean'/'Disk.lean').write_text(out,encoding='utf8')
