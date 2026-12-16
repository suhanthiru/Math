from fours import *
def edges(g,x,k):
    return [sum(1<<i for i in q) for q in combinations(masks(x),k) if all(g[i]>>j&1 for i,j in combinations(q,2))]
def search(B,s):
    n=len(B);p=(1<<n)-1
    R=[p^(1<<i)^x for i,x in enumerate(B)]
    q=p^s
    red=edges(R,q,3)
    blue=edges(B,q,3)
    bl=edges(B,q,2)
    def hits(x):return all(x&a for a in red)
    def ok(x):return not any(x&a==a for a in bl)
    sets=[];x=q
    while True:
        if hits(x) and not any(x&a==a for a in blue) and not any(hits(x^(1<<i)) for i in masks(x)):sets.append(x)
        if x==0:break
        x=(x-1)&q
    good=[sum(1<<j for j,y in enumerate(sets) if ok(x&y)) for x in sets]
    for i,u in enumerate(good):
        for j in masks(u):
            for k in masks(u&good[j]):
                if not sets[i]&sets[j]&sets[k]:return len(sets),(s,sets[i],sets[j],sets[k])
    return len(sets),None
if __name__=='__main__':
    for v in [11683,13515,1243,3251,4717]:print(v,search(paley(),v))
    for x in [1187,1195,3306,1260]:
        r=[0]*6
        for i in range(6):
            for j in range(i):
                if (x>>(i*(i-1)//2+j))&1:r[i]|=1<<j;r[j]|=1<<i
        print(x,r,[(j,w) for j,v in enumerate(r) for w in combinations(masks(v),3) if all(not r[a]>>b&1 for a,b in combinations(w,2))])
