from collections import Counter
from itertools import combinations
def allinfo():
    for k,row in enumerate([r for r in open('../r35.txt') if r.startswith('10 ')]):
        _,*g=map(int,row.split())
        deg=[x.bit_count() for x in g];m=sum(deg)//2;r=deg.count(2)
        if min(deg)<2 or m<15 or m==15 and r or r>2:continue
        marks=Counter()
        for i,j,v,w in combinations(range(10),4):
            if (g[i]>>j)&1 or (g[i]|g[j])>>v&1 or (g[i]|g[j]|g[v])>>w&1:continue
            marks[(g[i]&g[j]&g[v]&g[w]).bit_count()]+=1
        pairs=Counter(tuple(sorted((deg[i],deg[j]))) for i in range(10) for j in range(i) if (g[i]>>j)&1)
        W=28*pairs[2,2]+28*pairs[2,3]+3*pairs[2,4]+6*pairs[3,3]-2*marks[1]-7*marks[2]
        yield m,r,k,W,[pairs[3,3],pairs[3,4],pairs[4,4]],[marks[i] for i in range(5)]
if __name__=='__main__':
    for m,r,k,w,a,b in sorted(allinfo()):
        if not r:print(m,r,k,w,a,b)
