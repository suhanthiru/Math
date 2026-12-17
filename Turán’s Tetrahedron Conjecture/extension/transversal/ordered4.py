"""Independent integer checks for the sharp ordered-pair inequality.
Run python ordered4.py from this folder. Standard library only."""
from itertools import combinations,combinations_with_replacement as multis,product
from fractions import Fraction as F
from math import lcm
import orders

def proof():
    gset=[(i,j) for i in range(4) for j in range(i+1,4)]
    tset=list(combinations(range(4),3))
    edge=lambda i,j:(min(i,j),max(i,j))
    # Fourth position is omitted. Each pair of slots belongs to one matching.
    mats=[((0,i),tuple(j for j in range(1,4) if j!=i)) for i in range(1,4)]
    data=[]
    for bits in product((0,1),repeat=6):
        G=set(p for p,b in zip(gset,bits) if b)
        k=[sum(p in G for p in combinations(T,2)) for T in tset]
        for mask in range(15):
            h=[mask>>j&1 for j in range(4)]
            if any(x and v==0 for v,x in zip(k,h)):continue
            # Represent the receipt as a linear combination of 1/(2d[i]).
            form=[0]*4
            for M in mats:
                if not all(p in G for p in M):continue
                form[0]-=2  # the degrees will be in nonincreasing order
                for x,y in G:
                    if (x,y) not in M:form[x]+=1
                for T,c,inH in zip(tset,k,h):
                    if inH or c==3:continue
                    singles=[u for u in T if tuple(v for v in T if u!=v) in M]
                    assert len(singles)==1
                    form[singles[0]]+=2//c
            charge=[]
            for T,c,inH in zip(tset,k,h):
                if inH and c==3:
                    i,j,v=T
                    z=6-i-j-v
                    charge.append((i,j,edge(i,z) in G,edge(j,z) in G))
            data.append((tuple(form),tuple(charge)))
    evaluations=0
    alphabet=(1,2,3,4,5,7,8,9,12,15,16,20,25,50,101,1000)
    mult=2*lcm(*alphabet)**2
    for seq in multis(alphabet,4):
        d=seq[::-1]
        inv=[mult//(2*x) for x in d]
        YA={};YB={}
        for i,j in gset:
            a,b=d[i],d[j]
            u=min(mult//a,mult//(2*b))
            v=(mult-a*u)//b
            assert a*u+b*v==mult
            assert 0<=u<=inv[j] and 0<=v<=inv[j] and u+v<=inv[i]+inv[j]
            YA[i,j]=u;YB[i,j]=v
        for terms,requests in data:
            got=sum(t*u for t,u in zip(terms,inv))
            asked=sum(p*YA[i,j]+q*YB[i,j] for i,j,p,q in requests)
            assert got>=asked,(terms,requests,d,got,asked)
            evaluations+=1
    print('all supported tetrahedron-free flags',len(data),'grid checks',evaluations)

def global_test():
    def verify(w,G,H):
        n=len(w);S=sum(w);W=0;e=0;M=0
        D=[0]*n
        for i,j in G:
            D[i]+=w[j]
            if i!=j:D[j]+=w[i]
        assert sum(D)>0
        levels={}
        for i,j in G:
            strength=max(D[i],D[j])
            levels[strength]=levels.get(strength,0)+w[i]*w[j]*(1+(i!=j))
        price=F(0)
        for r,u in sorted(levels.items()):
            price+=F(u*r,2)+F((2*e+u)*u,4*r)
            e+=u
        for i,j,k in H:
            M+=w[i]*w[j]*w[k]*(6 if i<j<k else 3)
        assert (3*S*e-M)>=3*price>0
        assert 9*price*price>4*e**3
    orders.quad=verify
    orders.allsmall();orders.sharp()

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    proof();global_test()
