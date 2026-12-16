"""Diagnostic statistics only, never used as a lower bound."""
from stats import *
def run():
    trc=Counter();zbc=Counter();wedge=Counter();hit=Counter();states=Counter()
    for s in reps():
        cs=[Counter(v)for v in zip(*s)]
        scores=[dot(mul(mul(a,b),c),I) for a,b,c in s]
        trc[sum(scores)]+=1
        for (a,b,c),z in zip(s,scores):
            n=sum(x[y]==2 for x,y in zip(cs,(a,b,c)))
            if n==3:hit[tuple(sorted([rk[a],rk[b],rk[c]])),z]+=1
            w=mul(b,c)
            zbc[rk[w]==0,n,z]+=1
            if cs[1][b]==cs[2][c]==2:wedge[rk[a],rk[b],rk[c],z]+=1
    print('trace weights',sorted(trc.items()))
    print('BC zero',sorted(zbc.items()))
    print('wedge',sorted(wedge.items()))
    print('triple incidence',sorted(hit.items()))
if __name__=='__main__':run()

