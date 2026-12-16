"""Independent finite check for the strengthened three-priority obstruction.
Standard library only. This test uses set covers directly, without the
capacity inequalities from the paper or an arithmetic solver.
"""
from itertools import combinations, product
from collections import Counter
from typing import NamedTuple

def need(ok):
    if not ok:
        raise ValueError('failed cover audit')

class Part(NamedTuple):
    t: int
    u: int
    low: tuple
    @property
    def shape(self):
        return (self.t.bit_count(), self.u.bit_count())

def choices(m,k):
    return [sum(sub) for sub in combinations([1<<g for g in range(m.bit_length()) if m>>g&1], k)]

def part(L,t,u):
    need((t&u)==0 and (t|u)<L and min(t.bit_count(),u.bit_count())>=2)
    return Part(t,u,tuple([t]+choices(L^t,u.bit_count())))

def all_parts(n):
    L=(1<<n)-1
    for a in range(2,n-2):
        for b in range(2,n-a):
            for t in choices(L,a):
                for u in choices(L^t,b):
                    yield part(L,t,u)

def impossible(p,low):
    # One low set covers one of this agent's high sets, or two cover
    # their disjoint union. Nonnegativity suffices in either case.
    h=p.t|p.u
    return (any((p.t&~m)==0 or (p.u&~m)==0 for m in low) or
            any((h&~(a|b))==0 for a in low for b in low))

def check(n):
    parts=list(all_parts(n))
    rep={x.shape:x for x in parts if x.shape[1]>=3}
    raw=len(rep)*len(parts)**2
    tested=0
    remaining=Counter()
    for i in rep.values():
        # The first partition with a large U can be fixed by relabelling
        # the underlying goods. Retain the ordering of the other rows.
        possible=[j for j in parts if not impossible(i,j.low) and not impossible(j,i.low)]
        for j,k in product(possible,repeat=2):
            tested+=1
            if impossible(i,j.low+k.low):continue
            if impossible(j,i.low+k.low):continue
            if impossible(k,i.low+j.low):continue
            need(n==7 and i.shape in ((2,3),(3,3)) and j.shape==k.shape==(4,2))
            remaining[i.shape]+=1
    print('ground set',n,'partitions',len(parts),'triples',raw,'after pair tests',tested,
          'possible shapes for first row',dict(remaining))
    return set(remaining)

def sharp():
    # (mask of T, mask of U, values on goods 0..6, threshold).
    # The bounds concern only the abstract partition lemma.
    examples=[
        [(96,7,[5,5,7,1,1,8,8],15),
         (57,68,[4,1,9,3,3,7,9],16),
         (90,36,[1,4,9,3,3,9,7],16)],
        [(112,7,[1,7,7,1,4,4,6],13),
         (27,68,[4,5,7,4,4,1,11],16),
         (45,66,[4,7,5,4,1,4,11],16)]
    ]
    for rows in examples:
        parts=[part(127,t,u) for t,u,_,_ in rows]
        for i,(t,u,values,cap) in enumerate(rows):
            def v(m):
                return sum(w for g,w in enumerate(values) if m>>g&1)
            need(min(values)>0 and v(u)>v(t)>cap)
            need(all(v(m)<=cap for j,p in enumerate(parts) if j!=i for m in p.low))
        print('strict integer example verified for',[p.shape for p in parts])
    return set((rows[0][0].bit_count(),rows[0][1].bit_count()) for rows in examples)

if __name__=='__main__':
    need(not check(5))
    need(not check(6))
    need(check(7)==sharp()=={(2,3),(3,3)})
