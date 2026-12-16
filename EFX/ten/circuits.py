"""Simple old/labelled cycles for a single free item.
Each active (source) target of size b has r in 1..b-1 consumed old goods.
Zero means the target is taken whole on an envy edge. x means off cycle.
"""
from itertools import product,permutations
from collections import Counter
from pathlib import Path
def all_raw():
    for n in range(2,5):
        for sizes in product(range(1,7),repeat=4):
            if sum(sizes)!=9 or sum(a>1 for a in sizes)<3:continue
            for tag in product(*(range(x) for x in sizes[:n])):
                if sum(t>0 for t in tag)<2:continue
                yield tuple(zip(sizes[:n],tag)),sizes[n:]
def norm(u,z):
    a=min(u[k:]+u[:k] for k in range(len(u)))
    return (a,tuple(sorted(z)))
def name(c):
    q,z=c
    return 'T'+''.join(str(k) for k,r in q)+''.join(map(str,z))+'s'+''.join(str(r) for k,r in q)+'x'*len(z)
def lives(c):
    q,z=c;n=len(q)
    # An active recipient retains a singleton and needs just one other
    # singleton => the replacement is safe. Otherwise budget one free good.
    return sum(1 for i,(s,r) in enumerate(q) if q[(i+1)%n][1]>0 and not
                  (s-r==1 and r>0 and q[(i+1)%n][1]==1))>1
def roots():return sorted({norm(a,b) for a,b in all_raw()})
if __name__=='__main__':
    allc=roots();rest=[k for k in allc if lives(k)]
    print(len(allc),len(rest),Counter((len(c),sum(t>0 for b,t in c)) for c,z in rest))
    print(' '.join(name(c) for c in rest))
    Path('cycles.txt').write_text('\n'.join(name(c) for c in rest)+'\n')
