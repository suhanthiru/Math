"""Finite conservative game for the two plane contraction sites."""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
import json
from maps import OUT,check

words=[w for w in product(range(3),repeat=4) if all(w.count(x)%2==0 for x in range(3))]
def good(w):
    return w[0]!=w[2] and w[1]!=w[3]


def matching(xs):
    if not xs:
        yield ()
    else:
        u=xs[0]
        for i in range(1,len(xs)):
            for m in matching(xs[1:i]+xs[i+1:]):
                yield ((u,xs[i]),)+m


def permitted(xs,m):
    for base in (0,4):
        ends=set(range(base,base+4))
        if not ends<=set(xs):
            continue
        ret=[(x,y) for x,y in m if {x,y}<=ends]
        if ret and not any((x-y)%2==1 for x,y in ret):
            return False
        if not ret:
            # all four go through
            image=dict(m)
            if not all((image[x]-image[(x+1)%4])%2 for x in range(4)):
                return False
    return True


@lru_cache(None)
def options(w,x,y):
    ends=tuple(i for i,a in enumerate(w) if a in (x,y))
    images=[]
    for m in matching(ends):
        if not permitted(ends,m):
            continue
        choices={w}
        for a,b in m:
            extra=set()
            for v in choices:
                z=list(v)
                z[a]=x+y-z[a];z[b]=x+y-z[b]
                extra.add(tuple(z))
            choices.update(extra)
        images.append(frozenset(v for v in choices if v[:4] in words and v[4:] in words))
    check(images)
    return images


def annulus():
    bad={x+y for x,y in product(words,repeat=2) if not(good(x) and good(y))}
    counts=[len(bad)]
    while bad:
        after={w for w in bad if all(any(z<=bad for z in options(w,a,b))
                                      for a,b in combinations(range(3),2))}
        check(len(after)<len(bad))
        bad=after
        counts.append(len(bad))
    check(counts==[297,84,0])
    return counts


def partial_area():
    # The Lean proof uses only the possibility of swapping one adjacent pair,
    # or realizing an arbitrary adjacent flip on the other rim plus one here.
    def possible(w,h,bad):
        def flip(a,i):
            t=list(a)
            for j in [i,(i+1)%4]:
                t[j]=3-h-t[j]
            return tuple(t)
        x,y=w[:4],w[4:]
        if h in x:
            return True
        if any(flip(x,i)+y in bad for i in range(4)):
            return True
        return h not in y and all(any(flip(x,i)+flip(y,j) in bad for i in range(4))
                                  for j in range(4))
    bad={x+y for x,y in product(words,repeat=2) if not(good(x) and good(y))}
    counts=[len(bad)]
    while bad:
        after={w for w in bad if all(possible(q,h,bad)
              for q in (w,w[4:]+w[:4]) for h in range(3))}
        check(len(after)<len(bad))
        bad=after
        counts.append(len(bad))
    return counts

if __name__=='__main__':
    stats=dict(balanced=len(words),raw_pairs=len(words)**2,
               full_annulus=annulus(),weak_annulus=partial_area())
    print(stats)
    (OUT/'switches.json').write_text(json.dumps(stats,indent=2)+'\n')
