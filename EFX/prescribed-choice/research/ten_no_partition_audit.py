"""Independent exact replay by enumerating labelled allocations and deletions."""
from itertools import product,permutations
goods='udxyzvlgabpq'
Q=goods[:-2]
J='pq'
data={
 'u':(9000,100,6200), 'd':(1160,50,2200), 'x':(80,330,1500),
 'y':(310,160,1000), 'z':(320,170,1000), 'v':(1,5750,4650),
 'l':(6,1,20), 'g':(2,4500,4200), 'a':(5000,5000,23),
 'b':(5000,5000,27), 'p':(9004,9800,10000), 'q':(1,1,1)}
R=range(3)
def require(c,reason):
    if not c:raise ValueError(reason)

def canonical(x):
    return ''.join(sorted(x))

def tables(i):
    one={c:data[c][i]*2**len(goods)+2**j for j,c in enumerate(goods)}
    pay={}; need={}
    for word in product((0,1),repeat=12):
        bundle=canonical(c for c,b in zip(goods,word) if b)
        pay[bundle]=sum(one[c] for c in bundle)
        need[bundle]=max((sum(one[y] for y in bundle if y!=x) for x in bundle),default=0)
    require(len(set(pay.values()))==4096,'non-generic')
    return pay,need

def slots(assignment):
    parts=['','','']
    for y,u in zip(Q,assignment):
        if u<3:parts[u]+=y
    return tuple(map(canonical,parts))

def direct(i,y,parts):
    price,need=table[i]
    return all(price[y]>=need[x] for x in parts if x!=y)

table=list(map(tables,R))
def run():
    feasible=[]
    for word in product(range(4),repeat=len(Q)):
        a=slots(word)
        if all(direct(i,a[i],a+(J,)) for i in R):
            feasible.append(a)
    require(feasible==[('lu','ab','dvxyz')],'all partial witnesses')
    print('Partial assignments',4**len(Q),'witnesses',feasible)
    counts=[0]*4
    twins=[0]*3
    for word in product(R,repeat=len(Q)):
        a=slots(word)
        z=a+(J,)
        ok=[[direct(i,y,z) for y in z] for i in R]
        multiple=[sum(row[:3])>=2 for row in ok]
        require(sum(multiple)<=1,'two distinct flexible rows')
        for i in R:twins[i]+=multiple[i]
        omit={v for v in range(4) if any(all(ok[i][s] for i,s in enumerate(p))
                      for p in permutations(set(range(4))-{v}))}
        require(3 not in omit,'complete witness')
        counts[len(omit)]+=1
    print('Ordered partitions',3**len(Q),'by valid omissions',counts)
    print('With two or more acceptable slots',twins)
    require(twins==[840,1176,96] and counts[3]==0,'counts')
    offers=[]
    for x,h,k in (('udy','ablz','xvg'),('zvg','udy','ablx'),('ablx','ud','yzvg')):
        a=tuple(map(canonical,(h,k,J,x)))
        require(canonical(''.join(a))==canonical(goods),'partition')
        require(all(direct(i,a[i],a) for i in R),'individual offer')
        offers.append(x)
    require(canonical(''.join(offers))==canonical(Q),'offer cover')
    print('Three separately complete offers',offers)
    full=tuple(map(canonical,('ul','ab','pg','dxyzvq')))
    require(canonical(''.join(full))==canonical(goods),'four slots')
    for w in range(4):
        owners=next(p for p in permutations(set(range(4))-{w})
                   if all(direct(i,full[p[i]],full) for i in R))
        print('Omit',full[w],'assign',*(full[o] for o in owners))
    print('PASS')
if __name__=='__main__':run()
