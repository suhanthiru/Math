"""Exact slack counts, maximizers and edge lists for both Correia calculations."""
import heapq
from itertools import combinations
from collections import Counter
from fractions import Fraction as F

D=63_000_000_000_000_000_000
E=D//35
R=F(850186860353465557,1525535873058100000)
N,Q=R.as_integer_ratio()
M=35109959657848966980
B=F(13712639322115603,24605275456776000)
assert R<B
edges=sorted(combinations(range(7),3),key=lambda t:t[::-1])
def identify(h):
    es=[e for i,e in enumerate(edges) if h>>i&1]
    return len(es), [sum(i in e for e in es) for i in range(7)]," ".join("".join(map(str,e)) for e in es)
slacks=[Counter(),Counter()]
tops=[[],[]]
scales=[10**k for k in (4,5,6,7,8,9)]
with open("hosts.txt",encoding="ascii") as infile:
    for i,line in enumerate(infile):
        h,a,b,c,wb,ws,aut=map(int,line.split())
        num=E*h.bit_count()+a+b+c+6_000_000*wb
        den=D+6_000_000*ws
        anch=M-num+60*55731*ws
        gap=N*den-Q*num
        assert den>0 and gap>=0 and anch>=0
        for t,(g,d) in enumerate(((anch,D),(gap,Q*den))):
            if g==0:
                slacks[t][0]+=1
            for m in scales:
                if m*g<=d:
                    slacks[t][m]+=1
                else:
                    break
            if len(tops[t])<5 or g*tops[t][0][0].denominator<-tops[t][0][0].numerator*d:
                heapq.heappush(tops[t],(-F(g,d),h,aut))
                if len(tops[t])>5: heapq.heappop(tops[t])
assert i+1==1_295_600
for name,bag,top in zip(["Published Phi","Ratio"],slacks,tops):
    print(name, "counts (equality, then <=1e-4 to <=1e-9)", *(bag[k] for k in [0]+scales))
    assert bag[0]==1
    for val,h,aut in sorted(top,reverse=True):
        print("gap", -val, "mask",h,"aut",aut,"edges, degrees, list",*identify(h))
