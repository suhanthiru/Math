"""Polarization at the assigned layer, testing whether mixed residual gains are possible."""
from pairtags import *
from itertools import combinations_with_replacement as cr
def cap(s,a,b,c,x,y,z):
    E=possibilities(s,a,b)[x];F=possibilities(s,a,c)[y];G=possibilities(s,b,c)[z]
    allow=not set(E).intersection(F,G)
    return int(allow)+2*base(s,a,b,c)-int(c in E)-int(b in F)-int(a in G)
def rows(n):
    s=tuple((-1)**i for i in range(n))
    for a,b,c in cr(range(3*n),3):
        if a%3:continue # sorted, partial orbit
        opts=[range(len(possibilities(s,i,j))) for i,j in combinations((a,b,c),2)]
        for x,y,z in product(*opts):
            yield (a,b,c),(x,y,z),cap(s,a,b,c,x,y,z)
if __name__=='__main__':
    for n in range(1,7):
        C=Counter();hi=Counter();cases=[]
        for (a,b,c),p,L in rows(n):
            C[sum(p),L]+=1
            if L>0:
                hi[(c//3-a//3,sum(p),L)]+=1
                if n<=3:cases.append(((a,b,c),p,L))
        print(n,'bins',sorted(C.items()),'gain',hi)
        if n<=3:print(cases)
