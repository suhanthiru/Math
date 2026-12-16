"""Prescribe the entire nontrivial black subgraph as an arbitrary forest.

Usage: python code/six_trees.py
Input trees have vertex set range(1+len(T)) with no isolated vertices.
Sparse witnesses replace entries of a common valid base flow. We check
each result by incremental vertex sums and check the assembly hypotheses
on each input. The six-port piece is verified separately by six_pole.py.
"""
from collections import Counter
import gzip, json, argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from six_pole import PINS,Y,need,tables
from flows import valid,analyze
from black_trees import graph,table,trees,tree_adj,color,ball

def encode(obj):
    return json.dumps(obj,separators=(',',':')).encode('ascii')

def connected(adj,skip=None):
    nodes=[v for v in adj if v!=skip]
    seen={nodes[0]};q=list(seen)
    for v in q:
        for w in adj[v]:
            if w!=skip and w not in seen:q.append(w);seen.add(w)
    return len(q)==len(nodes)

def cubic(n,E):
    need(len(E)==3*n//2 and all(0<=a<n and 0<=b<n and a!=b for a,b in E))
    need(len({tuple(sorted(e)) for e in E})==len(E))
    need(Counter(v for e in E for v in e)==Counter({i:3 for i in range(n)}))

def coarse(forest,extensions):
    # At a singleton edge, start with a two-edge path and retain only its first edge.
    if not forest:
        E=list(combinations(range(4),2))
        return 4,E,[],[],(),{None:[1,2,3,3,2,1]}
    n=0;E=[];thin=[];marked=[];images=[];rings=[];blocks=[]
    for T in forest:
        tree_adj(T)
        U=T if len(T)>1 else [T[0],(T[0][1],2)]
        A,leaves,rungs,labels,k,F,black=graph(U)
        first=len(E);p=first+10*len(leaves)
        need(all(len(A[i])>=2 or len(A[j])>=2 for i,j in U))
        images.append([n+u for u in labels[0][:len(T)+1]])
        E.extend((a+n,b+n) for a,b in F)
        n+=k
        main=list(range(p,p+len(T)))
        marked+=main;thin+=main
        if len(T)==1:rungs=[]
        q=p+2*len(U)
        thin.extend(range(q,q+len(rungs)))
        rings.extend(range(len(E)-len(leaves),len(E)))
        blocks.append((A,leaves,labels,first,p,len(U),q,rungs))
    # Splice all local pole rings into one common ring.
    ends=[E[i][1]for i in rings]
    for j,i in enumerate(rings):
        E[i]=E[i][0],E[rings[(j+1)%len(rings)]][0]-2
    need(set(ends)=={E[i][1]for i in rings})
    # For each tree edge check the mod-two cut identity used in the proof.
    for A,leaves,L,first,p,m,q,rungs in blocks:
        for j in range(m):
            u=next(i for i,a in enumerate(A) if any(t==j for _,t in a))
            seen={u};walk=[u]
            for v in walk:
                for w,t in A[v]:
                    if t!=j and w not in seen:seen.add(w);walk.append(w)
            offset=E[first][0]
            s={offset+f[x] for f in L for x in seen if len(A[x])>1}
            cut={i for i,(a,b) in enumerate(E) if (a in s)!=(b in s)}
            for v in seen:
                if len(A[v])==1:
                    i=A[v][0][1]
                    cut^={p+i,p+m+i}
            need(cut=={p+j,p+m+j},'two tree copies',cut,p,m,j)
        for i,v in enumerate(leaves):
            z=E[first][0]+8*i
            root={z+j for j in range(8)}
            actual={h for h,(a,b)in enumerate(E) if (a in root)!=(b in root)}
            t=A[v][0][1]
            need(len(actual)==4 and actual-{p+t,p+m+t}<=set(rings))
    W={}
    for d in [None]+[i for i in thin if i not in marked]:
        w=[1]*len(E)
        for A,leaves,L,first,p,m,q,rungs in blocks:
            if d is not None and q<=d<q+len(rungs):
                x,y=color(A,rungs[d-q],True)
            else:x,y=color(A)
            w[p:q]=x+y
            for i,v in enumerate(leaves):
                z=A[v][0][1];k=first+10*i
                w[k:k+10]=extensions[None][x[z],y[z],1,1]
            # Include the extra rung of an augmented one-edge tree.
            for i,v in enumerate(u for u,a in enumerate(A)if len(a)==2):
                w[q+i]=x[A[v][0][1]]^x[A[v][1][1]]
        need(valid(n,E,w,d),'coarse flow',d)
        W[d]=w
    # Small independent brute force test of every selected status.
    if n<=22:
        D=analyze(n,E)
        need(all((D[j]is None)==(j in marked)for j in thin),'coarse oracle')
    return n,E,thin,marked,images,W

class Lift:
    def __init__(self,n,E,thin,tab):
        cubic(n,E)
        self.n0=n;self.E0=E;self.thin=thin;self.tab,self.choices=tab
        self.whiteblocks=H=[i for i in range(len(E)) if i not in thin]
        need(H and len(set(thin))==len(thin))
        B={};ports={};self.adj=A={}
        for j in H:
            for k,v in enumerate(E[j]):
                B.setdefault(v,set()).add(E[j][1-k])
                A.setdefault(v,[]).append(j)
                ports[j,v]=3*k
        need(min(map(len,B.values()))>=2 and len(B)>=3 and connected(B))
        need(all(connected(B,v) for v in B),'thick graph is not 2-connected')
        self.big=N=n+28*len(H);self.E=F=[E[j]for j in thin]
        self.loc={j:i for i,j in enumerate(thin)}
        self.start={};self.slot={j:[None]*6 for j in H}
        self.links={};self.aux={};self.main={}
        for k,j in enumerate(H):
            self.start[j]=len(F)
            F.extend((a+n+28*k,b+n+28*k)for a,b in Y)
        base={j:n+28*i for i,j in enumerate(H)}
        for v,L in sorted(A.items()):
            self.aux[v]=[]
            for i,j in enumerate(L):
                h=ports[j,v]
                self.main[j,v]=self.slot[j][h]=z=len(F)
                self.links[z]=(v,j,None)
                F.append((v,base[j]+PINS[h]))
                r=L[(i+1)%len(L)];g=ports[r,v]
                self.slot[j][h+1]=self.slot[r][g+2]=z=len(F)
                self.links[z]=(v,j,r)
                self.aux[v].append(z)
                F.append((base[j]+PINS[h+1],base[r]+PINS[g+2]))
        cubic(N,F)
        for j in H:
            need(len(set(self.slot[j]))==6)
            for p,k in enumerate(self.slot[j]):
                need(base[j]+PINS[p] in F[k])
        self.startlinks=min(self.links)
    def initial(self,w):
        x=[1]*len(self.E)
        for i,j in enumerate(self.thin):x[i]=w[j]
        for (j,v),k in self.main.items():x[k]=w[j]
        for j in self.whiteblocks:
            h=self.start[j];a=tuple(x[z]for z in self.slot[j])
            x[h:h+39]=self.tab[None,a]
        return x
    def change(self,x,w,hole):
        """Return the changed edge labels, with one explicit zero."""
        d={};active=set();q=None
        def setlink(k,t):
            d[k]=t
            _,a,b=self.links[k]
            active.add(a)
            if b is not None:active.add(b)
        if hole<self.startlinks:
            j=self.whiteblocks[(hole-len(self.thin))//39]
            q=hole-self.start[j]
            for v,z in zip(self.E0[j],self.choices[q,w[j]]):
                for k in self.aux[v]:setlink(k,z)
        else:
            v,j,r=self.links[hole]
            if r is None:
                k=next(k for k in self.aux[v]if j in self.links[k][1:])
                _,a,b=self.links[k];r=a if b==j else b
                z=2 if w[j]==1 else 1;diff=w[j]
            else:
                k=hole;z=diff=w[j]^w[r]
            for t in self.aux[v]:setlink(t,z^diff if t==k else z)
            for f in [j,r]:setlink(self.main[f,v],w[f]^diff)
        for f in sorted(active):
            a=tuple(d.get(k,x[k]) for k in self.slot[f])
            y=self.tab[q if f==j else None,a]
            k=self.start[f]
            d.update((k+i,s)for i,s in enumerate(y)if s!=x[k+i])
        return sorted((k,s)for k,s in d.items()if s!=x[k])
    def certify(self,forest,images,marked,W):
        x=self.initial(W[None])
        need(valid(self.big,self.E,x))
        black=[self.loc[j]for j in marked]
        embedded={u for U in images for u in U}
        actual={j for j,(u,v)in enumerate(self.E)if u in embedded and v in embedded}
        need(actual==set(black))
        need({frozenset(self.E[j]) for j in black}==
             {frozenset([U[u],U[v]]) for U,T in zip(images,forest,strict=True)for u,v in T})
        D=[]
        for i in range(len(self.E)):
            if i in black:continue
            if i<len(self.thin):
                y=self.initial(W[self.thin[i]])
                d=[(k,v)for k,v in enumerate(y) if v!=x[k]]
            else:d=self.change(x,W[None],i)
            need(len(d)==len(dict(d)) and dict(d).get(i)==0)
            debt=Counter()
            for k,s in d:
                need(0<=s<=3 and (k==i)==(s==0))
                for v in self.E[k]:debt[v]^=s^x[k]
            need(not any(debt.values()),'debt',i)
            D.append([i,d])
        need(len(D)+len(black)==len(self.E))
        return dict(forest=forest,n=self.big,edges=self.E,embedded_vertices=images,
                    coarse=dict(n=self.n0,edges=self.E0,retained=self.thin),
                    base=''.join(map(str,x)),black=black,deletions=D)

def example(forest,P=None,tab=None):
    if P is None:P=table()
    if tab is None:tab=tables()
    n,E,thin,marked,images,W=coarse(forest,P)
    return Lift(n,E,thin,tab).certify(forest,images,marked,W)

def play(z,d):
    w=list(map(int,z['base']))
    for k,t in d:w[k]=t
    return w

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--limit',type=int,default=10)
    p.add_argument('--radius',type=int,default=4)
    args=p.parse_args()
    tab=tables();P=table()
    mixed=[[(0,1)],[(1,0)],[(0,1),(1,2)],[(0,1),(1,2),(2,3),(1,4)]]
    small=list(trees(args.limit))
    saved={};seen=[]
    for label,L in [('empty',[])]+[(str(i),[T])for i,T in enumerate(small)]+[
             ('forest',mixed),('ball',[ball(args.radius)])]:
        z=example(L,P,tab)
        # Additionally replay full vectors for individual trees on <=4 vertices
        # and for a separate disconnected prescription.
        if label in ['empty','0','1','2','3','forest','ball']:
            saved[label]=z
            if label!='ball':
                for h,d in z['deletions']:
                    need(valid(z['n'],z['edges'],play(z,d),h),'absolute replay')
        row=[label,z['n'],len(z['black']),len(z['deletions']),sha256(encode(z)).hexdigest()]
        print(*row,flush=True)
        seen.append(row)
    out={'sizes_and_digests':seen,'examples':saved}
    path=Path('certificates/six_trees.json.gz')
    path.write_bytes(gzip.compress(encode(out),mtime=0))
    print('Total',len(seen),'graphs,',sum(r[3] for r in seen),'white deletion witnesses.',flush=True)
if __name__=='__main__':main()
