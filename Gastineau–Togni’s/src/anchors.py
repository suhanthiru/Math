"""Small hand-checkable enumeration in the manuscript.

For each larger length m, grow just one tree. Use position 0 followed
by the smallest separation of consecutive linked images. Dashes are
impossible on the short cycle for m >= 9. Only 499 prefixes are visited.
No SAT solver or imported enumeration code is used.
"""
from collections import Counter
from pathlib import Path


def enumerate_words(m, levels):
    ring = set(range(m))

    def legal(a,b,step):
        if min(a,b)<0:
            return a!=b
        return step<=abs(a-b)<=m-step

    def last(a,b,c):
        # Which symbol d can cover the part not covered by I(a),B(b),B(c)?
        needed = ring.copy()
        for x,r in ((a,1),(b,2),(c,2)):
            if x>=0:
                needed.difference_update(y%m for y in range(x-r,x+r))
        allowed = ring | ({-1} if m<=7 else set())
        for j in needed:
            allowed.intersection_update({j,(j+1)%m})
        return allowed

    def closed(p,missing):
        if not legal(p[-1],p[0],p[1]):
            return False
        if any((i+1)%m in missing for i in missing):
            return False
        q = p[-3:]+p[:3]
        return all(q[i+3] in last(*q[i:i+3]) for i in range(3))

    def grow(p,missing):
        n=len(p)
        levels[n]+=1
        if n>=5 and n%2 and closed(p,missing):
            yield p
        if n==m:
            return
        options=missing | ({-1} if m<=7 else set())
        if n>=3:
            options &= last(*p[-3:])
        for d in sorted(options):
            if legal(p[-1],d,p[1]):
                yield from grow(p+(d,),missing-{d})

    levels[1]=1
    for d in range(2,m//2+1):
        yield from grow((0,d),ring-{0,d})


def orbit(m, p):
    n=len(p)
    pairs=[(i,j) for i,j in enumerate(p) if j>=0]
    for swapped in range(1+(m==n)):
        links = [(j,i) for i,j in pairs] if swapped else pairs
        for x,y in links:
            for a in (-1,1):
                for b in (-1,1):
                    q = ['-']*n
                    for u,v in links:
                        q[a*(u-x)%n]='0123456789a'[b*(v-y)%m]
                    yield f'{n} {m} '+''.join(q)


def check():
    total, closed = 0,0
    words,rows=set(),set()
    for m in (5,7,9,11):
        levels=Counter()
        accepted=Counter()
        for p in enumerate_words(m,levels):
            o=set(orbit(m,p))
            words.update(o)
            rows.add(min(o))
            accepted[len(p)]+=1
        print('m',m,'prefix counts',[levels[j] for j in range(1,m+1)],
              'closed by n',[accepted[n] for n in range(5,m+1,2)])
        total+=sum(levels.values())
        closed+=sum(accepted.values())
    expected=Path('proofs/words.txt').read_text().splitlines()
    assert len(expected)==len(words) and set(expected)==words
    print(total,'prefixes,',closed,'closed,',len(rows),'orbits,',len(words),'anchored words.')
    assert (total,closed,len(rows),len(words))==(499,66,16,310)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    check()
