"""F2^9 as row-major 3x3 matrices, representing the trace tensor."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product,permutations
from pathlib import Path

def bits(x):
    while x:
        i=(x&-x)
        yield i.bit_length()-1
        x-=i

def basis(seq):
    r={}
    for x in seq:
        while x:
            j=x.bit_length()-1
            if j in r: x^=r[j]
            else:
                r[j]=x
                break
    return tuple(r.values())
def rref(seq):
    xs=sorted(basis(seq))
    for j,x in enumerate(xs):
        bit=1<<(x.bit_length()-1)
        for i in range(j+1,len(xs)):
            if xs[i]&bit:xs[i]^=x
    return tuple(xs)
def span(b):
    s=[0]
    for x in b:
        s+= [v^x for v in s]
    return s
def dot(x,y):return (x&y).bit_count()%2
def perp(b):
    return rref(x for x in range(1,512) if not any(dot(x,y) for y in b))
def tr(x):
    return (x&273)|((x&34)<<2)|((x&136)>>2)|((x&4)<<4)|((x&64)>>4)
def mul(a,b):
    v=0
    for i in bits(a):
        v^= ((b>>(3*(i%3)))&7)<<(3*(i//3))
    return v
def rank(x):return len(basis((x&7,(x>>3)&7,x>>6)))
def f3(x):return x&7,x>>3&7,x>>6
I=273
rk=[rank(x) for x in range(512)]
GL=[x for x in range(512) if rk[x]==3]
inv={x: next(y for y in GL if mul(x,y)==I) for x in GL}
def action(p,q,r,t):
    a,b,c=t
    return (mul(mul(p,a),inv[q]),mul(mul(q,b),inv[r]),mul(mul(r,c),inv[p]))
def cy(t):
    a,b,c=t
    yield a,b,c
    yield c,a,b
    yield b,c,a
    yield tr(a),tr(c),tr(b)
    yield tr(b),tr(a),tr(c)
    yield tr(c),tr(b),tr(a)
def generators():
    return (I^2, 140, 266) # check
def tab():
    rows=[list(map(int,l.split())) for l in Path(__file__).with_name('classes.tsv').read_text().splitlines()]
    assert len(rows)==496
    # Columns stored as a basis of the annihilator.
    for n,(i,lb,*d) in enumerate(rows):
        assert i==n and len(d)==len(basis(d))
        yield n,lb,perp(d)
def line_table():
    out={}
    for n,lb,b in tab():
        if len(b)!=2: continue
        t=tuple(sorted(span(b)[1:]))
        st=[t]
        out[t]=(n,lb)
        while st:
            v=st.pop()
            for w in [tuple(sorted(map(tr,v)))]+[tuple(sorted(mul(g,x) for x in v)) for g in generators()]:
                if w not in out:st.append(w)
                else: assert out[w]==(n,lb)
                out[w]=(n,lb)
    assert len(out)==43435
    return out
if __name__=='__main__':
    L=line_table()
    for n in range(478,492):
        sets=[x for x,t in L.items() if t[0]==n]
        t=sets[0]
        print(n,L[t][1],sorted(map(rank,t)),t,len(sets))
    for a in (1,17,273):
        print(a, Counter(lb for t,(_,lb) in L.items() if a in t))

