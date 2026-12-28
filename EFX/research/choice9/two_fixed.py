"""Exact test of keeping two slots from a partition with three possible omissions."""
from itertools import permutations, combinations
from collections import Counter

Q,J,M,T=511,3584,4095,192
base=(
 (62,16,0,32,2,0,42,22,0,0,62,0),
 (66,33,4,64,6,0,0,27,35,0,99,0),
 (20,10,2,29,2,0,20,23,16,0,0,41),
 (1765,1599,1,1800,955,144,1560,37,1230,147,3365,1180))
def require(ok,msg):
    if not ok:
        raise ValueError(msg)
def bits(x):
    while x:
        yield x&-x
        x &= x-1
def lists(row):
    v=[sum(row[y.bit_length()-1]*16384+y for y in bits(x)) for x in range(M+1)]
    require(min(v[1:])>0 and len(set(v))==M+1,'subset sums')
    return v,[max((v[x-y] for y in bits(x)),default=0) for x in range(M+1)]
prices=list(map(lists,base))

def partitions(goods,parts):
    if parts==1:
        yield (sum(goods),)
        return
    for count in range(len(goods)-parts+1):
        for subset in combinations(goods[1:],count):
            rem=[g for g in goods[1:] if g not in subset]
            for p in partitions(rem,parts-1):
                yield (goods[0]+sum(subset),)+p

def options(p):
    allow=[]
    for v,d in prices:
        t=max(d[x] for x in p)
        allow.append({x for x in p if v[x]>=t})
    choices={q[3] for q in permutations(p) if all(q[i] in allow[i] for i in range(3))}
    return choices,choices&allow[3]

def changes(group):
    out=set()
    for P in group:
        for a,b in combinations(P,2):
            keep=[q for q in P if q!=a and q!=b]
            for x,y in partitions(list(bits(a+b)),2):
                out.add(tuple(sorted(keep+[x,y])))
    return out

def main():
    W=[]
    for p in partitions([J]+list(bits(Q)),4):
        for q in permutations(p[1:]):
            if all(v[x]>=max(d[y] for y in (*q,J)) for x,(v,d) in zip(q,prices)):
                W.append(q)
    old=(49,14,T)
    require(set(W)=={(17,46,T),(17,14,T),old} and all(sum(p)!=Q for p in W),'witnesses')
    require(all(p==old or any(v[x]<v[y] for x,y,(v,_) in zip(p,old,prices)) for p in W),'Pareto')
    require(all(prices[0][0][p[0]]<prices[0][0][T] for p in W),'step')
    require([(i,j) for i,(v,_) in enumerate(prices[:3]) for j in range(3)
             if v[old[i]]<v[old[j]]]==[(0,2)],'envy')
    print('Witnesses',sorted(W))
    v,d=prices[3]
    require(v[Q]>2*d[J] and max(v[x+y] for x,y in combinations(bits(Q),2))<d[J],'chooser')
    total=Counter()
    group=[];two=[];offer=set()
    for p in partitions([J]+list(bits(Q)),4):
        opts,ok=options(p)
        require(not ok,'intact EFX')
        total[len(opts),p[0]==J]+=1
        offer.update(opts)
        if len(opts)>=3:group.append(p)
        if len(opts)==2 and p[0]==J:two.append(p)
    require(sum(total.values())==34105 and len(group)==10 and len(two)==15,'initial counts')
    require(max(offer,key=v.__getitem__)==358 and v[358]<d[J],'maximum offer')
    print('Intact partitions by successes and equality of first slot to J',dict(sorted(total.items())))
    print('Best intact offer',358,v[358],'threshold',d[J],'outside total',v[Q])
    pool=changes(group)
    require(len(pool)==1649,'coverage')
    hist=Counter()
    for p in pool:
        opts,ok=options(p)
        require(not ok,'two-slot repair')
        hist[len(opts)]+=1
    print('Repartitions from three choices',len(pool),'assignments',24*len(pool),dict(sorted(hist.items())))
    more=changes(two)
    secret=[p for p in sorted(more) if len(options(p)[0])==4]
    require(len(secret)==5 and (3,268,720,3104) in secret,'secretive repairs')
    print('Repartitions from two choices with exact J',len(more),'secretive',len(secret))
    for p in secret:
        q=next(q for q in two if len(set(p)&set(q))==2)
        print(q,sorted(options(q)[0]),'->',p,'chooser',sorted(options(p)[1]))
    print('PASS')
if __name__=='__main__':
    main()
