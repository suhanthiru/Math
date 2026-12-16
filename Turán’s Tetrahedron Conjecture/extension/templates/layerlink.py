"""Search the space of single-vertex links on ordered-layer supports."""
from itertools import combinations,combinations_with_replacement,product,permutations
from collections import Counter,defaultdict
from functools import cache
from time import monotonic
import sys
start=monotonic()
def log(*a):print('%.2f'%(monotonic()-start),*a,flush=True)
V=range(3)
def edge(u,v,w):
    t=[u,v,w]
    c=[j%3 for j in t]
    if len(set(c))<=1:return False
    return all(not (i%3!=j%3 and i%3!=k%3 and
                     (j-i)%3== (1 if min(i,j)//3%2==0 else 2) and
                     (k-i)%3== (1 if min(i,k)//3%2==0 else 2))
               for i,j,k in ((u,v,w),(v,w,u),(w,u,v)))
def es(p):
    # p contains class-0 numbers 0,3,6,... with prescribed signs
    return {(i,j,k) for i,j,k in combinations_with_replacement(tuple(t+i for t in p for i in V),3) if edge(i,j,k)}
def idx(i,j):
    if i>j:i,j=j,i
    return j*(j+1)//2+i
def rot(m):
    return sum(((m>>idx((i+1)%3,(j+1)%3))&1)<<idx(i,j) for i,j in combinations_with_replacement(V,2))
def mass(m):return sum(m>>idx(i,j)&1 for i,j in product(V,V))
def flips(m):return sum(((m>>idx((-i)%3,(-j)%3))&1)<<idx(i,j) for i,j in combinations_with_replacement(V,2))
def feasible(A,m):
    return all(not all(m>>idx(a,b)&1 for a,b in combinations(t,2)) for t in A)
@cache
def rules(s=0):
    return [u for u in range(64) if feasible(es((0,)),flips(u) if s else u)]
@cache
def catalog(s):
    e=es((0,3 if s else 6))
    nr=3 if s else 6
    def bit(i,j):
        if j<3:return 1<<idx(i,j)
        if i<3:return 1<<(12+3*i+j-nr)
        return 1<<(6+idx(i-nr,j-nr))
    avoid=[]
    for t in e:
        if min(t)<3<=max(t):
            mask=0
            for i,j in combinations(t,2):mask|=bit(i,j)
            avoid.append(mask)
    out={}
    for i in rules():
        for j in rules(s):
            labels=i|(j<<6)
            blocks=[m>>12 for m in avoid if (m&4095)&~labels==0]
            out[i,j]=tuple(x for x in range(512) if all(x&b!=b for b in blocks))
    return out
def test():
    log('types',len(rules()),Counter(map(mass,rules())))
    for s in range(2):
        C=catalog(s)
        log('opposite signs',s,'possible',sum(map(len,C.values())))
        T=defaultdict(list)
        for (i,j),X in C.items():
            n=max(t.bit_count() for t in X)
            T[mass(i),mass(j)].append(n)
        for i in range(6):
            log(i,[max(T[i,j],default=-1) for j in range(6)])
        for i in sorted(rules()):
            if min(i,rot(i),rot(rot(i)))!=i:continue
            log('type',i,'mass',mass(i),'best',
                [max((t.bit_count() for j in rules(s) if mass(j)==k for t in C[i,j]),default=-1) for k in range(6)])
if __name__=='__main__':test()
