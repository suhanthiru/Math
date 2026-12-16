"""Marked tight graphs. Extra edge costs are exact first differences."""
from collections import deque
from functools import lru_cache
import numpy as np
from rank import subsets,flowcut

def states(g,n):
    B=g['vertices'];E=g['edges'];s,t=B,B+1
    W=sum(w for i,j,w in E)+1
    S=[];Z=[]
    for a in subsets(n):
        cap=[{} for _ in range(B+2)]
        for i,j,w in E:
            cap[i][j]=cap[i].get(j,0)+w
            cap[j][i]=cap[j].get(i,0)+w
        for i in range(n+1):
            u=s if a>>i&1 else t
            cap[i][u]=cap[u][i]=W
        val=0
        while True:
            Q=[s];parent={s:None}
            for v in Q:
                for j,w in cap[v].items():
                    if w>0 and j not in parent:parent[j]=v;Q.append(j)
                if t in parent:break
            if t not in parent:break
            b=W;j=t
            while j!=s:
                i=parent[j];b=min(b,cap[i][j]);j=i
            j=t
            while j!=s:
                i=parent[j];cap[i][j]-=b;cap[j][i]+=b;j=i
            val+=b
        Q=[t];back={t}
        for v in Q:
            for j in cap[v]:
                if cap[j][v]>0 and j not in back:back.add(j);Q.append(j)
        assert not set(parent)&back
        Z.append([int(i in parent)-int(i in back) for i in range(B)])
        S.append(val)
    return np.array(Z,np.int8).T,np.array(S,np.int32)

def link(n,g,h,a,b):
    extra=g['vertices']-n-1
    def embed(i):return i if i<=n else i+extra
    E=[e[:] for e in g['edges']]
    E.extend([embed(i),embed(j),w] for i,j,w in h['edges'])
    assert a!=embed(b)
    E.append([a,embed(b),1])
    return dict(vertices=extra+h['vertices'],edges=E)

def diff(U,V):
    return (np.asarray(U)*np.asarray(V)<0).astype(np.int16)
