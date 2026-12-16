"""Utilities and constructive rounding for a closed set of boundary colors.

A pattern column is packed in base 4, least significant block first.
Zero and the three nonzero digits stand for {}, {0,2}, {1,2}, {0,1}.
The group operation is bitwise XOR, and the normalized total is 3.
The closed set, possibly a proper subset of the full universe, is read
from a text file. No LP or graph isomorphism package is needed.
"""
from functools import lru_cache,reduce
from itertools import combinations,permutations,product,combinations_with_replacement
from pathlib import Path
from operator import xor
import gzip,json,argparse
from third_round import require,hierarchy
from triples import verify,info

def positions(x,q):
    return tuple((x>>(2*i))&3 for i in range(q))


def exchange(q,L,E,I,A):
    # Return normalized child patterns after removing I from L and A
    # from E, and exchanging these equally large sets of columns.
    X=[c for k,c in enumerate(L) if k not in I] + [E[k] for k in A]
    Y=[c for k,c in enumerate(E) if k not in A] + [L[k] for k in I]
    t=reduce(xor,X)
    if not all(positions(t,q)):return
    return transform(tuple(X),t,q),transform(tuple(Y),t,q)


@lru_cache(None)
def recolor(c,t,q):
    R=0
    for i in range(q):
        a,b=(c>>(2*i))&3,(t>>(2*i))&3
        if a==b:a=3
        elif a==3:a=b
        R+=a<<(2*i)
    return R


def transform(pattern,t,q):
    return tuple(sorted(recolor(c,t,q) for c in pattern))


class Strategy:
    def __init__(self,q,source=None):
        self.q=q
        source=source or f'cert/game{q}.txt.gz'
        with (gzip.open(source,'rt') if str(source).endswith('.gz') else open(source)) as f:
            lines=[s.split() for s in f]
        self.sides=[tuple(map(int,s[:-1])) for s in lines]
        m=len(lines)
        self.id={a:i for i,a in enumerate(self.sides)}
        self.win=[]
        self.K=[]
        for a,s in zip(self.sides,lines):
            require(len(a)==q and tuple(sorted(a))==a and min(a)>=0 and max(a)<4**q,'side')
            require(all(sum(v>0 for v in positions(c,q))<=2 for c in a),'label load')
            require(reduce(xor,a)==4**q-1,'nonzero totals')
            require(len(s[-1])==m and set(s[-1])<={'0','1'},'bitset')
            self.win.append(s[-1])
            if all(sum(bool((c>>(2*i))&3) for c in a)<=2 for i in range(q)):
                self.K.append(a)
        require(len(self.id)==m,'duplicate')
        self.init=tuple(3*4**i for i in range(q))
        require(self.has(self.init,self.init),'root pair')
        self.sets=[tuple(combinations(range(q),i)) for i in range(q//2+1)]
        self.digits=(0,5,6,3)

    def has(self,u,v):
        return u in self.id and v in self.id and self.win[self.id[u]][self.id[v]]=='1'

    @lru_cache(maxsize=500000)
    def choices(self,u,I,e):
        return [A for A in self.sets[len(I)] if (b:=exchange(self.q,u,e,I,A)) and self.has(*b)]

    @lru_cache(maxsize=100000)
    def response(self,u,v,I,J,c):
        require(self.has(u,v),'unavailable parent')
        for e in self.K:
            ips=self.choices(u,I,e)
            if not ips:continue
            js=self.choices(v,J,e)
            for A in ips:
                for B in js:
                    if len(set(A)&set(B))==c:return e,A,B
        raise ValueError(('no response',u,v,I,J,c))

    def assign(self,blocks,K,patt,t):
        # Assign the parities to their physical labels, then use each
        # one-active block's blank for one of the remaining double uses.
        q=self.q
        raw=[recolor(c,t,q) for c in patt]
        doubles=[e for e,z in zip(K,raw) for _ in range(2-sum(v>0 for v in positions(z,q)))]
        for i,(bits,dbl) in enumerate(blocks):
            active=[]
            for e,z in zip(K,raw):
                color=(z>>(2*i))&3
                if color:
                    active.append(e)
                    bits[e]=self.digits[color]
            if len(active)==1:
                dbl[doubles.pop()]=7^bits[active[0]]
            else:require(len(active)==2,'internal pattern')
        require(not doubles,'unallocated extras')

    def round(self,n,E,nodes=None):
        q=self.q
        edges=[];idx=[]
        for j,(a,b,w) in enumerate(E):
            require(type(w)is int and 1<=w<=q and 0<=a<b<n,'format')
            edges.extend([(a,b)]*w)
            idx.extend([j]*w)
        if nodes is None:nodes=hierarchy(n,edges,q)
        require(nodes[-1].children[0] is None,'root at an exterior vertex')
        blocks=[({}, {}) for _ in range(q)]
        for B in nodes[-1].bundles[:2]:
            self.assign(blocks,B,self.init,4**q-1)
        def encode(e):
            return sum(self.digits.index(bits.get(e,0))<<(2*i) for i,(bits,dbl) in enumerate(blocks))
        def sortpart(B,S,t):
            order=sorted((recolor(encode(e),t,q),e) for e in B)
            return tuple(c for c,e in order),tuple(i for i,(c,e) in enumerate(order) if e in S)
        for h in reversed(range(len(nodes))):
            L,R,K=nodes[h].bundles
            I,J,cells=info(nodes,h)
            t=reduce(xor,map(encode,L))
            require(t==reduce(xor,map(encode,R)) and all(positions(t,q)),'parent')
            U,ii=sortpart(L,I,t)
            V,jj=sortpart(R,J,t)
            p,A,B=self.response(U,V,ii,jj,len(cells[3]))
            names=[list(g) for g in cells]
            align=[names[2*(j in A)+(j in B)].pop() for j in range(q)]
            self.assign(blocks,align,p,t)
        W=[]
        for bits,dbl in blocks:
            for b in (1,2,4):
                row=[0]*len(E)
                for e,z in bits.items():row[idx[e]]+=bool(z&b)
                for e,z in dbl.items():row[idx[e]]+=2*bool(z&b)
                W.append(row)
        verify(n,E,q,W)
        return W


def pack(q):
    raw=Path(f'.work/game{q}.txt').read_bytes()
    Path(f'cert/game{q}.txt.gz').write_bytes(gzip.compress(raw,mtime=0))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('q',type=int)
    p.add_argument('--pack',action='store_true')
    a=p.parse_args()
    if a.pack:pack(a.q)
    T=Strategy(a.q)
    print('STRATEGY',a.q,'sides',len(T.sides),'K',len(T.K),'states',sum(s.count('1') for s in T.win))
