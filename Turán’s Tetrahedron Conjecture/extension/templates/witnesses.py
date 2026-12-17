"""Exact layer witness check on weak orders of the slots.
Standard library only. Signs are arbitrary and assigned by layer.
"""
from itertools import product, combinations
def direction(v,w,S):
    i,a=v;j,b=w
    return (b-a)%3==S[min(i,j)]%3
def allowed(f,S):
    if len({v[1] for v in f})==1:return False
    return all(sum(direction(v,w,S) for w in f)<=1 for v in f)
def check():
    forms=[0]*4
    for n in range(1,4):
        for heights in product(range(1,n+1),repeat=3):
            if len(set(heights))!=n:continue
            for classes in product(range(3),repeat=3):
                f=list(zip(heights,classes))
                k=len(set(classes))
                for S in product([-1,1],repeat=n+1):
                    if allowed(f,S):continue
                    for level in (0,1):
                        choices=[a for a in range(3) if all(allowed([v,w,(level,a)],S) for v,w in combinations(f,2))]
                        assert len(choices)==1,(f,S,level,choices)
                        forms[k]+=1
    print('prefix witnesses by number of classes',forms[1:])
    col=tuple(range(3));S=(1,)
    def ok(a,b,c):return allowed([(0,a),(0,b),(0,c)],S)
    for f in product(col,repeat=3):
        if not ok(*f):continue
        k=len(set(f))
        # Which pairs of a missing cyclic triple can be charged by
        # an added edge for which the opposite vertex is the witness?
        xx=[]
        for i in range(3):
            a,b,c=f[i],f[(i+1)%3],f[(i+2)%3]
            for j in col:
                if not ok(a,b,j) and ok(a,c,j) and ok(b,c,j):xx.append((a,b,c,j))
        if k==2:
            assert len(xx)==2 and all(a==b for a,b,c,j in xx)
        else:
            assert len(xx)==3 and all(a!=b for a,b,c,j in xx)
    print("one-layer charge checks passed")
if __name__=="__main__":check()
