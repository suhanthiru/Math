"""Finite controls for the two-row fixed point, independent of physical J and Y."""
from itertools import permutations
from collections import Counter
from random import Random

def require(condition,reason):
    if not condition:raise ValueError(reason)

counts=Counter()
def run(n,weights,levels):
    N=(1<<n)-1
    agents=range(3)
    prices=[[sum(w[j] for j in range(n) if s>>j&1) for s in range(N+1)] for w in weights]
    require(all(len(set(v))==N+1 for v in prices),'tie')
    rho=[[max((v[s^(1<<j)] for j in range(n) if s>>j&1),default=0)
          for s in range(N+1)] for v in prices]
    full=[]
    for t in agents:
        i,j=sorted(set(agents)-{t})
        full.append([(p,N-p,max(rho[t][p],rho[t][N-p])) for p in range(1,N)
                     if prices[i][p]>rho[i][N-p] and prices[j][N-p]>rho[j][p]])
    def available(t,l):
        i,j=sorted(set(agents)-{t})
        return [(p,q,r) for p,q,r in full[t] if prices[i][p]>=l[i] and prices[j][q]>=l[j]]
    def image(l):
        return [min((r for p,q,r in available(t,l)),default=None) for t in agents]
    l=levels[:]
    seq=[]
    start=image(l)
    if all(e is None for e in start):return 'no pair',0
    if any(e is not None and e<l[t] for t,e in enumerate(start)):return 'already complete',0
    seen=set()
    while True:
        require(tuple(l) not in seen,'cycle')
        seen.add(tuple(l))
        u=image(l)
        require(all(e is not None and e>=l[t] for t,e in enumerate(u)),'growth or availability')
        for order in permutations(agents):
            d=l[:]
            for i in order:
                d[i]=u[i]
                require(all(v is not None and v>=u[t] for t,v in enumerate(image(d))),'intermediate')
        if u==l:break
        seq.append(tuple(u))
        l=u
    for t in agents:
        i,j=sorted(set(agents)-{t})
        h=prices[t].index(l[t])
        for p,q,r in available(t,l):
            if r!=l[t]:continue
            parent,other,owner=(p,q,j) if h&p else (q,p,i)
            require(h&parent==h and (parent-h).bit_count()==1,'deletion missing')
            require(prices[t][h]>rho[t][other] and prices[owner][other]>rho[owner][h],'failed transfer')
    spare=set()
    for t in agents:
        i,j=sorted(set(agents)-{t})
        for p in range(1,N):
            if prices[i][p]<l[i]:continue
            q=N-p
            while q:
                q=(q-1)&(N-p)
                if (N-p-q).bit_count()==1 and prices[j][q]>=l[j] and prices[i][p]>rho[i][q] and prices[j][q]>rho[j][p]:
                    spare.add(t)
                    break
            if t in spare:break
    counts[n,len(spare)]+=1
    require(len(spare)==3,'one spare missing')
    return 'admissible',len(seq)

def main():
    data=Counter()
    rnd=Random(49173)
    for n in range(4,9):
        for rep in range(1200):
            step=1<<(n+1)
            width=1 if rep<8 else 60
            weights=[]
            for i in range(3):
                order=list(range(n))
                rnd.shuffle(order)
                weights.append([rnd.randrange(16,16+width)*step+(1<<j) for j in order])
            levels=[max(1,(sum(w)//2-(13 if rep<8 else rnd.randrange(1,105))*step))|1 for w in weights]
            # Even subset prices guarantee strict separation from the starting floors.
            k,rounds=run(n,[[2*x for x in w] for w in weights],[2*y+1 for y in levels])
            data[k]+=1
            if k=='admissible':
                data['maximum strict raises']=max(data['maximum strict raises'],rounds)
                data['all intermediate checks']+=18*(rounds+1)
    require(data['admissible']>30 and data['maximum strict raises']>=1,'coverage')
    print('PASS',dict(data),dict(counts))

if __name__=='__main__':main()
