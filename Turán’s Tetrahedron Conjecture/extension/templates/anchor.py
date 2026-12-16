"""Search obstructions to link degree 5 with 3 anchors.
Every triangle of layers is read in an order with cyclic edges across
the three coordinates. A fourth vertex gives a set of allowed slots
and thereby an upper bound for its link back to the anchors.
"""
from fiber import *
from itertools import combinations_with_replacement as cwr
def extra():
    result=set()
    for s,last,pos,new in product(range(2),range(2),range(4),range(2)):
        sig=[0,s,last];sig.insert(pos,new)
        def vertex(i,k):
            slot=pos if i==3 else i+(i>=pos)
            if s and i<3:k=((i>0)-k)%3
            return slot*6+sig[slot]*3+k
        def F(i,j,l,a,b,h):
            return edge(vertex(i,a),vertex(j,b),vertex(l,h))
        assert all(edge(a,6+b,12+h)==F(0,1,2,a,b,h) for a,b,h in product(V,repeat=3))
        out=tuple(sorted(tuple(sum(int(F(i,j,3,a,b,h))<<(3*a+b) for a,b in product(V,V)) for i,j in combinations(V,2)) for h in V))
        result.add(out)
    return sorted(result)
def singles():
    return [t for t in covers(masks(12,18)) if sum(map(pop,t))>=16 and min(map(pop,t))>=3]
def samples():
    T=extra()
    print('patterns',len(T))
    for p in T:print(p)

@cache
def adj(x,a):
    return sum((1<<j) for j in V if any(a>>i&1 and x>>(3*i+j)&1 for i in V))
@cache
def singlescore(x,y,z):
    best=0
    for a in range(8):
        b=7^adj(x,a)
        while True:
            c=7^(adj(y,a)|adj(z,b))
            best=max(best,pop(a)+pop(b)+pop(c))
            if not b:break
            b=(b-1)&(7^adj(x,a))
    return best
def triple(st):
    return tuple(sum(singlescore(x&m,y&n,z&p) for m,n,p in A) for A in PATT for x,y,z in [st])
PATT=extra()
def scan():
    C=defaultdict(Counter);tot=0
    for x,y,s in covers(masks(12,18)):
        a=pop(x);b=pop(y)
        if max(a,b)>7 or min(a,b)<2 or a+b+pop(s)<16:continue
        z=s
        while z:
            c=pop(z)
            if a+b+c>=16 and c<=7:
                val=triple((x,y,z))
                C[tuple(sorted([a,b,c],reverse=True))][max(val)]+=1
                tot+=1
            z=(z-1)&s
    for t in sorted(C):log(t,sorted(C[t].items()))
    log(tot,singlescore.cache_info())
if __name__=='__main__':scan()
