"""An exact counting obstruction for the sign theorem, k = 20.

Run from the root. Only the Python standard library is needed.
The dual variables weight nonreturning-walk extension identities and
disjointness bounds. There is no floating-point arithmetic in this file.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import gzip
import json

CERT = Path('certificates/sign_walks.json.gz')

def require(test,*error):
    if not test:
        raise ValueError(error)

# Vertex letters are S_0, S_1, S_2, R_0, R_1, R_2, N, in order.
# S_t: positive end of a source, with t outgoing factor edges in the ideal.
# R_t: positive end of a mixed edge, with t such edges.
# N:   negative end of a mixed edge. Both incoming factor edges are present.
# Word tuples alternate vertex letters and edge letters (0 factor, 1 matching).
def group(v):
    return v//3

def multiplicity(v,e):
    if e==1:
        return 1
    return 2 if v==6 else v%3

def neighbors(v,e):
    if e==1:
        return ((0,1,2),(6,),(3,4,5))[group(v)]
    return (1,2,4,5) if v==6 else (6,)

def canonical(w):
    return min(w,w[::-1])

def make_rows(p,k=20):
    """Return words, extension equations, edge bounds and group totals.

    For orientably symmetric words the count is still of oriented walks.
    One variable is used for each reversal class, with no factor of two.
    """
    pop = (k,p-k//2,p-k//2)
    words = {}
    def index(w):
        return words.setdefault(canonical(w),len(words))

    current=[(v,) for v in range(7)]
    for w in current:
        index(w)
    eq=[]
    bounds=defaultdict(Counter)
    for _ in range(7):
        following=[]
        for w in current:
            for e in (0,1):
                d=multiplicity(w[-1],e)-int(len(w)>1 and w[-2]==e)
                if not d:
                    continue
                row=Counter({index(w):-d})
                for v in neighbors(w[-1],e):
                    u=w+(e,v)
                    following.append(u)
                    j=index(u)
                    row[j]+=1
                    first=canonical(u[:3])
                    bounds[first,group(v)][j]+=1
                eq.append(row)
        current=following
    le=[]
    for (edge,g),row in sorted(bounds.items()):
        # Each unoriented edge has two orientations. If the starting edge
        # word equals its reversal, x_edge already counts both of them.
        factor=1+int(edge[0]==edge[2])
        row=Counter({j:factor*a for j,a in row.items()})
        row[index(edge)]-=pop[g]
        le.append(row)
    return list(words),eq,le,pop

def check(p,weights,verbose=True):
    words,eq,le,pop=make_rows(p)
    require(len(weights)==len(eq)+len(le),'wrong number of multipliers',p)
    totals=[0]*len(words)
    for i,(row,weight) in enumerate(zip(eq+le,weights,strict=True)):
        require(type(weight) is int and (i<len(eq) or weight>=0),'invalid multiplier',i)
        for j,x in row.items():
            totals[j]+=weight*x
    require(min(totals[7:])>=0,'negative coefficient outside vertex columns',p)
    mins=[min(totals[:3]),min(totals[3:6]),totals[6]]
    lower=sum(n*a for n,a in zip(pop,mins,strict=True))
    require(lower>0,'no contradiction',p,mins,lower)
    if verbose:
        print('p',p,'minima',*mins,'lower bound',lower,'max |weight|',max(map(abs,weights)))
    return lower

def moore(p,k):
    """Can a subcubic shore have 2p vertices and 2k outgoing edges?

    Rejection uses the interpolated Moore lower bound. Acceptance here
    merely means this necessary test succeeded. Inputs allow halves.
    """
    if p<k:
        return True
    if p<=0 or k<0:
        return False
    z=Fraction(3*(p-k),3*p-k)
    def L(x):
        i=int(x)
        return 2**i*(1+x-i)
    return p>=sum(L(j*z) for j in range(7))

def jumps():
    # s = size of a large final component, b = its number of incoming arcs
    # u,h,t count its immediate predecessors (sources, mixed singletons,
    # nonsingletons). p counts the strict ancestors and all sources.
    possible=[]
    for s in range(20,39):
        for b in range((s+3)//2,21):
            if not moore(s,b):
                continue
            for u in range(min(b,10)+1):
                for t in range(b-u+1):
                    h=b-u-t
                    if 4*u+2*h+4*t>40:
                        continue
                    for p in range(10+h+7*t,48):
                        if 48<=p+s<=66:
                            continue
                        if not moore(p-u-Fraction(h,2),20-2*u-Fraction(h,2)):
                            continue
                        possible.append((s,b,u,h,t,p))
    require(possible==[(20,14,0,14,0,24),(20,14,0,14,0,25)],possible)
    require(not moore(Fraction(39,2),Fraction(25,2)),'union after stripping')
    print('Possible (s,b,u,h,t,p):',possible,'and final union excluded.')

def main():
    rows=json.loads(gzip.decompress(CERT.read_bytes()))
    require(set(rows)==set(map(str,range(48,67))),'incomplete range')
    for p in range(48,67):
        check(p,rows[str(p)])
    jumps()

if __name__=='__main__':
    main()
