from lattice import *
def compatible(s,a,kind):
    pairs=tuple(combinations(range(len(a)),2))
    M=[masks(sigpair(s,i,j),a[i],a[j],kind(i,j)) for i,j in pairs]
    S=[(sum((s>>k&1)<<h for h,k in enumerate(t)),*(pairs.index(p) for p in combinations(t,2))) for t in combinations(range(len(a)),3)]
    for x in product(*M):
        if all(triple(b,x[i],x[j],x[k]) for b,i,j,k in S):
            yield tuple(x)
def test():
    hit=0;Cnt=Counter()
    for s in range(16):
        for v in (1,2,3):
            pair={0,v}
            def tagf(i,j):return 6 if ((i in pair)==(j in pair)) else 5
            for a in product(*[[m for m in layers(s>>j&1) if mass(m)==4] for j in range(4)]):
                if tag(a[0])+tag(a[v]) or sum(map(tag,a)):continue
                for codes in compatible(s,a,tagf):
                    if hit<5:log('two lines',s,pair,a,codes)
                    hit+=1;Cnt[s,v]+=1
    log('cases',hit,Cnt)
if __name__=='__main__':test()
