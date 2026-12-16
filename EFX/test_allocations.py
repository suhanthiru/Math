"""Exercise physical expansions, tied branches, extreme sizes and bound failures."""
from allocate_types import allocate, check
from baseline import is_efx0
from extension import bases
from random import Random
from itertools import product
from fractions import Fraction

def literal(m,v,x):
    items=[t for t,k in enumerate(m) for _ in range(k)]
    stock=[[g for g,h in enumerate(items) if h==t] for t in range(len(m))]
    a=[[stock[t].pop() for t,k in enumerate(b) for _ in range(k)] for b in x]
    if not is_efx0([[r[t] for t in items] for r in v],a):
        raise AssertionError((m,v,x))

def test():
    rng=Random(20261216)
    count=0
    for m in [(0,0,0),(2,),(7,0),(7,2,1),(3,7,9),(0,4,1),(20,),(20,0),(8,8,4)]:
        v=[[rng.randint(0,9) for _ in m] for _ in range(4)]
        literal(m,v,allocate(m,v)); count+=1
    for a,b,c in bases():
        m=[c,a+8,b+(12 if b>=6 else 0)]
        for v in [
            [[0,0,0]]*4,
            [[1,1,1]]*4,
            [[3,1,1],[0,3,2],[1,2,3],[2,1,2]],
            [[rng.randint(0,3),Fraction(rng.randint(3,9),3),rng.randint(1,3)] for _ in range(4)]
        ]:
            literal(m,v,allocate(m,v)); count+=1
    huge=[10**12+7,10**12+3,10**12+19]
    v=[[1,2,3],[1,2,1],[1,2,2],[3,3,3]]
    print("Huge case",huge,allocate(huge,v))
    print(count,"full physical EFX0 expansions passed")
    # Test sharpness of UNIFORM lifting from small bases, not EFX itself.
    for a,bid in [(6,Fraction(3001,1000)),(5,3),(6,3)]:
        v=[[1,bid,0]]*4
        good=lift=0
        for s in product(range(a+1),repeat=3):
            if sum(s)>a: continue
            for j,k in product(range(4),repeat=2):
                x=[[u,int(i==j),int(i==k)] for i,u in enumerate((*s,a-sum(s)))]
                try: check([a,1,1],v,x)
                except ValueError: continue
                good+=1
                try: check([a+4,1,1],v,[[u+1,y,z] for u,y,z in x])
                except ValueError: continue
                lift+=1
        if not good or bool(lift)!=(a==6 and bid==3): raise AssertionError((a,bid,good,lift))
        print("A =",a,"B value =",bid,"base EFX0",good,"extendible",lift)

if __name__=='__main__': test()
