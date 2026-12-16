"""Construct twelve equally likely walks on any quarter-integral point
with a full binary hierarchy. No precomputed certificate is required.
Use Strategy4().round(n, E), where 0 <= u < v < n in (u, v, 4*x_uv).
"""
from functools import lru_cache,reduce
from itertools import product
from operator import xor
import random
from block_strategy import Strategy,recolor,positions
from third_round import require,hierarchy
from triples import verify,info

active=[sum(bool(x) for x in positions(c,4)) for c in range(256)]
matches=[sum((not x)<<i for i,x in enumerate(positions(c,4))) for c in range(256)]
count=list(map(int.bit_count,range(16)))


@lru_cache(None)
def options():
    out=[]
    for tags in product(range(4),repeat=8):
        cols=[0]*4
        for j,a in enumerate(tags):
            cols[a]+=1<<j
        if all(active[x]<=2 for x in cols):
            out.append(tuple(cols))
    require(len(out)==16524,'new bundles')
    random.Random(193).shuffle(out)
    return out


def special(data):
    i,j,cells=data
    if len(i)==len(j)==len(cells[3])==1:
        return next(iter(i)),next(iter(j))


def accepted(x,y,request):
    t=x[0]^x[1]^x[2]^x[3]
    if active[t]!=4:return False
    if request:
        u,v=request
        return count[matches[x[u]^t]|matches[y[v]^t]]<=2
    return (all(count[matches[c^t]]<2 for c in x) or
            all(count[matches[c^t]]<2 for c in y))


def describe(L,K,I,A,m):
    # Keep the names of the two groups in the order used by transition.
    ix=tuple(i for i,e in enumerate(L) if e in I)
    ax=tuple(i for i,e in enumerate(K) if e in A)
    pair=None
    if m:
        x=[e for e in L if e not in I]+[e for e in K if e in A]
        y=[e for e in L if e in I]+[e for e in K if e not in A]
        a,b=m
        if a not in x:a,b=b,a
        pair=x.index(a),y.index(b)
    return ix,ax,pair


def transition(L,desc):
    I,A,pair=desc
    x=tuple(v for i,v in enumerate(L) if i not in I)
    y=tuple(v for i,v in enumerate(L) if i in I)
    other=tuple(i for i in range(4) if i not in A)
    def good(K):
        return accepted(x+tuple(K[i] for i in A),y+tuple(K[i] for i in other),pair)
    return good


@lru_cache(maxsize=100000)
def response(L,R,D,E):
    ii,A,_=D
    jj,B,_=E
    m=(ii[0],jj[0]) if len(ii)==len(jj)==1 and A==B else None
    require(accepted(L,R,m),'unacceptable input')
    l,r=transition(L,D),transition(R,E)
    for k in options():
        if l(k) and r(k):return k
    raise ValueError(('no response',L,R,D,E))


class Strategy4(Strategy):
    def __init__(self):
        self.q=4
        self.digits=(0,5,6,3)
        self.init=(3,12,48,192)
    def round(self,n,E,nodes=None,initial=None):
        edges=[];idx=[]
        for j,(a,b,w) in enumerate(E):
            require(type(w)is int and 1<=w<=4 and 0<=a<b<n,'format')
            edges.extend([(a,b)]*w);idx.extend([j]*w)
        if nodes is None:nodes=hierarchy(n,edges,4)
        if initial is None:
            require(nodes[-1].children[0] is None,'root at an exterior vertex')
            blocks=[({}, {}) for _ in range(4)]
            for B in nodes[-1].bundles[:2]:
                self.assign(blocks,B,self.init,255)
        else:
            # A forest of pending triangles after both shores were started.
            blocks=initial
        def encode(e):
            return sum(self.digits.index(bits.get(e,0))<<(2*i) for i,(bits,dbl) in enumerate(blocks))
        def sortpart(B,t):
            a,b=zip(*sorted((recolor(encode(e),t,4),e) for e in B))
            return a,b
        exchanges=[info(nodes,h) for h in range(len(nodes))]
        marks=[special(d) for d in exchanges]
        for h in reversed(range(len(nodes))):
            L,R,K=nodes[h].bundles
            _,r,l=nodes[h].children
            I,J,cells=exchanges[h]
            A=set(cells[2]+cells[3])
            B=set(cells[1]+cells[3])
            names=sum(cells,[])
            t=reduce(xor,map(encode,L))
            require(t==reduce(xor,map(encode,R)) and active[t]==4,'parent')
            U,Lu=sortpart(L,t)
            V,Rv=sortpart(R,t)
            D=describe(Lu,names,I,A,marks[l] if l is not None else None)
            F=describe(Rv,names,J,B,marks[r] if r is not None else None)
            self.assign(blocks,names,response(U,V,D,F),t)
        W=[]
        for bits,dbl in blocks:
            for b in (1,2,4):
                row=[0]*len(E)
                for e,z in bits.items():row[idx[e]]+=bool(z&b)
                for e,z in dbl.items():row[idx[e]]+=2*bool(z&b)
                W.append(row)
        verify(n,E,4,W)
        return W
