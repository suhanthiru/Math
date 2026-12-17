"""Independent physical tests of the unbounded four-choice exchange.
No solver, no file of certificates and no ten-bit tables are needed.
"""
import sys, random
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from four_exchange import exchange

def require(test,item):
    if not test:raise ValueError(item)

def bundle(m):
    return {i for i in range(m.bit_length()) if m>>i&1}

class Row:
    def __init__(self,row):
        self.values=row
    def __getitem__(self,k):
        return sum(self.values[j] for j in bundle(k))

def check(w,sizes,ra,rb,extra):
    nx,ny,nz=sizes
    n=nx+ny+nz+2+extra
    require(all(len(v)==n and min(v)>=0 for v in w),'weights')
    def block(j,k):
        return sum(1<<g for g in range(j,j+k))
    x=1,block(1,nx),block(1+nx,ny),block(1+nx+ny,nz)
    f=1<<(n-1-extra)
    r,l=block(1,ra),block(1+nx,rb)
    free=block(n-extra,extra)
    j,y=exchange(x,list(map(Row,w)),r,l,f,free)
    old=list(map(bundle,x))
    new=list(map(bundle,y))
    def total(i,b):return sum(w[i][g] for g in b)
    require(sum(map(len,new))==len(set.union(*new)),'overlap')
    require(set.union(*new)<=set(range(n)),'new good')
    for i in range(4):
        for other in new:
            for h in other:
                require(total(i,new[i])>=total(i,other-{h}),(j,x,y,w,i,h))
    require(total(2,new[2])>total(2,old[2]),'b did not gain')
    if j==4:
        require(new[0]==old[0],'s lost')
        require(total(3,new[3])>total(3,old[0]),'z beats t')
        if ra==1:
            require(len(new[3])==1 and total(3,new[3])==max(w[3]),'favorite missing')
            outside=set(range(n))-bundle(r+f)-old[0]-old[3]
            for g in outside:
                for h in outside:
                    require(total(3,new[3])>total(3,{g,h}),'a pair attained t')
    else:
        require(total(0,new[0])>total(0,old[0]),'s did not gain')
    for order in permutations(range(4)):
        if order.index(2)<min(order.index(1),order.index(3)):
            first=next(i for i in order if new[i]!=old[i])
            require(total(first,new[first])>total(first,old[first]),'bad priority')
    return j

def samples():
    # s owns 0, a owns 1,2, b owns 3,4,5, p owns 6,7,8. Good 9 is free.
    for j in range(1,5):
        w=[[10,7,2,2,2,1,1,1,1,5],
           [2,6,4,4,4,0,3 if j==1 else 9,0,0,3],
           [11,1,8,4,4,2,1,0,0,1],
           [9 if j==3 else 1,8,1,4 if j==2 else 1,4 if j==2 else 1,0,3,3,3,1]]
        w=[[Fraction(u,2*i+3) for u in row] for i,row in enumerate(w)]
        require(check(w,(2,3,3),1,2,0)==j,('missed branch',j))
    print('Rational examples for all four outcomes passed.')

def small_outsider():
    # Only the two sources must be split into nonempty parts. A residual
    # ten-good case has a larger fourth bundle, but the local lemma does not.
    for size in (0,1):
        w=[[10,7,2,2,2,1]+[1]*size+[5],
           [2,6,4,4,4,0]+[2]*size+[3],
           [11,1,8,4,4,2]+[1]*size+[1],
           [0,0,0,0,0,0]+[1]*size+[0]]
        require(check(w,(2,3,size),1,2,0)==1,'fourth bundle')
    print('Empty and singleton fourth bundles passed.')

def negatives():
    w=[[10,4,4,1,1,1,0,2,2,3],
       [1,8,0,4,5,4,0,1,1,4],
       [11,1,0,9,4,4,2,0,0,1],
       [2,1,1,0,1,1,0,6,6,1]]
    def reject(expected):
        try:check(w,(3,3,2),2,2,0)
        except ValueError as e:
            if str(e)==expected:return
            raise
        raise ValueError('accepted violation of '+expected)
    reject('first claim threshold')
    w[0][-1]=25
    reject('spare good')
    w[0][-1]=3
    w[0][7]=11
    reject('old EFX0')
    w[0][7]=2
    w[2][0]=10
    reject('cycle comparisons')
    print('Rejected a failed threshold, pool ceiling, old deletion and strict gain.')

def perturbed(trials=400):
    # The first row of the table is common in unconstrained examples.
    # Perturb the four critical configurations to stress all branches.
    rng=random.Random(651461)
    counts=Counter()
    for k in range(trials):
        j=k%4+1
        w=[[10,7,2,2,2,1,1,1,1,5],
           [2,6,4,4,4,0,3 if j==1 else 9,0,0,3],
           [11,1,8,4,4,2,1,0,0,1],
           [9 if j==3 else 1,8,1,4 if j==2 else 1,4 if j==2 else 1,0,3,3,3,1]]
        extra=k%7
        for row in w:
            row[:]=[200*x+rng.randrange(11) for x in row]+[rng.randrange(11) for _ in range(extra)]
        # Preserve the old source inequalities also at exact ties.
        w[3][6]+=40
        counts[check(w,(2,3,3),1,2,extra)]+=1
    require(min(counts[j] for j in range(1,5))>=10,'missing exchange branch')
    print('Small perturbations with up to six extra goods.',dict(counts))

def varied(trials=800):
    rng=random.Random(982257)
    cnt=Counter()
    sizes_seen=set()
    def share(n,t,m=0):
        bars=sorted([0,t-m*n]+[rng.randrange(t-m*n+1) for _ in range(n-1)])
        return [m+j-i for i,j in zip(bars,bars[1:])]
    for k in range(trials):
        na,nb,np=[rng.randint(2,6) for _ in range(3)]
        rb=rng.randrange(1,nb)
        ra=[1,na-1,max(1,na-2)][k%3]
        if k%3==2:rb=1
        spare=rng.randrange(4)
        sizes_seen.add(na+nb+np+2+spare)
        def extras():return [rng.randrange(121) for _ in range(spare)]
        def own():return share(ra,95)+share(na-ra,25)
        w=[[120]+share(ra,110,10)+share(na-ra,5)+share(nb,100)+share(np,120)+[20]+extras(),
           [rng.randrange(201)]+share(na,120,10)+share(rb,115)+share(nb-rb,5)+share(np,120)+[10]+extras(),
           [121]+own()+share(nb,120)+share(np,120)+[20]+extras(),
           [rng.randrange(181)]+own()+share(nb,120)+share(np,120)+[20]+extras()]
        cnt[check(w,(na,nb,np),ra,rb,spare)]+=1
    require(min(sizes_seen)<10 and max(sizes_seen)>=20,'size coverage')
    print('Ties, zeros and up to three additional free goods.',trials,'states, sizes',
          sorted(sizes_seen),'branches',dict(cnt))

if __name__=='__main__':
    samples()
    small_outsider()
    negatives()
    perturbed()
    varied()
