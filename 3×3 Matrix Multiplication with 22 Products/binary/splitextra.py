"""Classify ALL extra simple pairs of a split-equality rectangular span."""
from splitrows import *
from collections import Counter
def space_sig(d,e,z,w,l):
    hi=tuple(highterm(*v)[:2] for v in setup(d,e,z,w))
    ps=[pair(a,b)for a,b in hi]
    for v,s in l:
        ps.extend(pair(v<<3,tr(q&511))^pair(v<<6,tr(q>>9))for q in s)
    p,k=eliminator(ps)
    assert len(p)==16 and not k
    return hi,p
def reduce(p,v):
    x=0
    while v:
        j=v.bit_length()-1
        if j in p:v^=p[j][0]
        else:x|=1<<j;v^=1<<j
    return x
def points(case):
    hi,p=space_sig(*case)
    low=[];high=[]
    for a in range(8,512,8):
        _,ker=eliminator([reduce(p,pair(a,1<<j))for j in range(9)])
        for b in span(ker)[1:]:
            (low if rank(a)==1 else high).append((a,b))
    assert set(hi).issubset(high)
    assert len(low)==sum(sum(map(len,graph(s))) for v,s in case[-1])
    return low,high
if __name__=='__main__':
    allsets=lists(json.loads(Path('splitwide.json').read_text(encoding='ascii')))
    hist=Counter()
    for j,v in enumerate(allsets):
        a,b=points(v)
        hist[len(a),len(b)]+=1
    print(sorted(hist.items()),flush=True)
    print(Counter({h:sum(i for (a,b),i in hist.items()if b==h)for h in set(b for a,b in hist)}))

