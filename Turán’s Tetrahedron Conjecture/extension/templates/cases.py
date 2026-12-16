"""Read exceptional records and check a candidate's shape in integer arithmetic."""
from itertools import combinations,product,permutations,combinations_with_replacement as mons
from collections import Counter
V=range(7)
triples=sorted(combinations(V,3),key=lambda v:v[::-1])
pairs=sorted(combinations(V,2),key=lambda v:v[::-1])
def read_cases(file='seven.special'):
    with open(file) as f:
        for rec in f:
            if rec.strip():yield list(map(int,rec.split()))
class Template:
    def __init__(self,d,e):
        self.d=d;self.e=e
        self.arcs={(i,j) for i,j in product(V,repeat=2) if d>>(7*i+j)&1}
        self.rainbow={v for i,v in enumerate(triples) if e>>i&1}
        self.table={}
        for v in product(V,repeat=3):
            a,b,c=sorted(v)
            self.table[v]=int((a,b,c) in self.rainbow or (a==b and (a,c) in self.arcs) or (b==c and (b,a) in self.arcs))
        assert not any(all(self.table[t] for t in combinations(q,3)) for q in mons(V,4))
        self.cores=[u for u in sorted(self.rainbow) if all(sum((i,j) in self.arcs for j in u)==1 for i in u)]
        self.stations=[(u,tuple(self.sum(u,u,(i,)) for i in V)) for u in self.cores]
        self.good=[u for u,s in self.stations if set(s)=={5}]
        self.twins=[(i,j) for i,j in pairs if all(self.table[i,a,b]==self.table[j,a,b] for a,b in mons(V,2))]
    def sum(self,u,v,w):return sum(self.table[p] for p in product(u,v,w))
    def display(self,full=False):
        print("Twins",self.twins,"cores",len(self.cores),"stationary",self.good)
        if full:
            print("arcs",*[''.join(map(str,p)) for p in sorted(self.arcs)])
            print("triples",*[''.join(map(str,p)) for p in sorted(self.rainbow)])
            print("scores",self.stations[:5])
if __name__=='__main__':
    import sys
    cnt=Counter()
    for i,d,e,mode,h in read_cases(*sys.argv[1:]):
        t=Template(d,e)
        cnt[mode,bool(t.good),bool(t.twins)]+=1
        if mode!=1 or not t.twins:
            print(i,d,e,mode,h)
            t.display(mode!=1)
    print(cnt)
