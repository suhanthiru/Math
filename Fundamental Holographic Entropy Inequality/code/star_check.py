"""Verify that all 19 words are necessary within the 54-word star box.

This is a positive-witness search. It constructs a map on the nine pins
and all other 53 star words when any one of the 19 is omitted. It then
checks those raw words with every ambient distance. No external packages.
"""
import itertools
from collections import deque
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify_t8 import L,R,PARTIES,WORDS,pin,legal,check

def source(code):
    star = ['ABDFH','ABEGH','ACDGH','ACEFH']
    chosen = {s for s,k in zip(star,code) if k}
    chosen.update(s[:-1] for s,k in zip(star[1:],code[1:]) if k==2)
    check(legal(sum(1<<i for i,(s,_) in enumerate(L) if s in chosen)), 'word')
    x = sum(1<<j for j,s in enumerate([t for t,b in L for _ in range(b)]) if s in chosen)
    check(x.bit_count()==sum(code),'level')
    return x

def run():
    names = [''.join(map(str,c)) for c in itertools.product((0,2),range(3),range(3),range(3))]
    X = [source(tuple(map(int,c))) for c in names]
    check(len(set(X))==54, 'star box')
    pins = [(pin(L,t,1),pin(R,t,1)) for t in PARTIES]
    table = dict(pins)
    # Choose only nested prefix outputs to speed up the positive search.
    columns = [set(t) for t,b in R for _ in range(b)]
    must = [sum(1<<j for j,T in enumerate(columns)
                if S<T or (S==T and j<i)) for i,S in enumerate(columns)]
    grouped = [[] for _ in range(15)]
    y = pins[0][1]
    while True:
        if all((y&m)==m for j,m in enumerate(must) if (y>>j)&1):
            grouped[y.bit_count()].append(y)
        if not y:break
        y = (y-1)&pins[0][1]
    choices = [[y for y in grouped[x.bit_count()] if all(
        (x^a).bit_count()>=(y^b).bit_count() for a,b in pins)] for x in X]
    partners = [[] for _ in X]
    for i,x in enumerate(X):
        for j,z in enumerate(X):
            if i==j:continue
            d = (x^z).bit_count()
            rows = [sum(1<<k for k,b in enumerate(choices[j])
                        if (u^b).bit_count()<=d) for u in choices[i]]
            if any(r!=(1<<len(choices[j]))-1 for r in rows):
                partners[j].append((i,rows))

    def assign(skip,D,Q):
        while Q:
            j=Q.popleft()
            for i,rows in partners[j]:
                if i==skip:continue
                old = D[i]
                for k,w in enumerate(rows):
                    if not D[j]&w:D[i]&=~(1<<k)
                if not D[i]:return None
                if D[i]!=old:Q.append(i)
        branch=[(d.bit_count(),i) for i,d in enumerate(D) if i!=skip and d.bit_count()>1]
        if not branch:return D
        _,i=min(branch)
        a=D[i]
        while a:
            b=a&-a
            nextD=D.copy()
            nextD[i]=b
            result=assign(skip,nextD,deque([i]))
            if result:return result
            a-=b
        return None

    for name in WORDS.split():
        skip=names.index(name)
        D=assign(skip,[(1<<len(c))-1 for c in choices],
                 deque(j for j in range(54) if j!=skip))
        check(D is not None, 'no deletion witness')
        witness=table.copy()
        for i,x in enumerate(X):
            if i==skip:continue
            check(D[i].bit_count()==1,'choice')
            y=choices[i][D[i].bit_length()-1]
            check(0<=y<1<<50 and witness.setdefault(x,y)==y,'output or pin')
        for x,z in itertools.combinations(witness,2):
            check((witness[x]^witness[z]).bit_count()<=(x^z).bit_count(),'distance')
    print('Checked all 19 one-word omissions on the 54-word box with all pins.')

if __name__=='__main__':run()
