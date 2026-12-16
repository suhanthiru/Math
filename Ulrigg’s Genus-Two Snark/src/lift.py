"""Reference reconstruction of the quotient, its branched cover and the mark.

Each line of sphere output: V f p F x_1 y_1 ... x_f y_f, then 2V-4
oriented triangular faces. F=0 is the sentinel for f=3. The root is 01.
"""
from collections import Counter,deque
from itertools import combinations
from maps import check,walk,trace,audit,edges
import sys

def key(i,j):
    return (min(i,j),max(i,j))

class Sphere:
    def __init__(self,line,even=False):
        n,f,p,g,*data=map(int,line.split())
        self.n=n
        self.p=p
        self.g=g
        self.marks=list(zip(data[:2*f:2],data[1:2*f:2]))
        self.ts=list(zip(data[2*f::3],data[2*f+1::3],data[2*f+2::3]))
        self.fixed=set()
        if even:
            check(f==2 and p==0 and g>=2)
            self.fixed={x for x,y in self.marks if x==y}
            self.marks=[(x,y) for x,y in self.marks if x!=y]
            f=len(self.marks)
        self.f=f
        self.output=line.strip()
        check(len(self.ts)==2*n-4)
        self.t=len(self.ts)
        self.spike={key(x,y):i for i,(x,y) in enumerate(self.marks)}
        self.left={(a,b):i for i,t in enumerate(self.ts) for a,b in walk(t)}
        L=self.left
        check(len(L)==3*self.t and all(a!=b and (b,a) in L for a,b in L))
        self.adj=[[L[b,a] for a,b in walk(t)] for t in self.ts]
        check(all(len(set(r))==3 for r in self.adj))
        self.E=sorted((i,j) for i,j in L if i<j)
        self.dual={e:key(L[e],L[e[::-1]]) for e in self.E}
        self.root=self.dual[0,1]
        self.pairs={d:e for e,d in self.dual.items()}
        check(len(self.pairs)==len(self.E))
        self.block={self.root}|{self.dual[e] for e in self.spike}
        self.singular=({g} if f==2 or even else set())|{x for x,y in self.marks}|self.fixed
        check(len(self.singular)==3 and len(self.spike)==f)
        d=Counter(v for t in self.ts for v in t)
        if even:
            check(min(self.singular)>=1 and all(x>=2 for x in self.fixed))
            aim=[3,5]+[6]*(n-2)
            aim[g]=4
            for x in self.fixed:aim[x]=3
        else:
            check(min(self.singular)>=2 and 2<=p<n)
            aim=[4,4]+[6]*(n-2)
            if f==2:
                check(g!=p)
                aim[g]=3
            aim[p]+=1
        for x,y in self.marks:
            check(g not in (x,y) or f==3)
            check(x not in self.fixed and y not in self.fixed)
            aim[x]-=2;aim[y]-=1
        check(all(d[i]==aim[i] for i in range(n)))
        # The dual sign along an edge is one iff the corresponding primal
        # edge is used oddly in three arbitrary paths to a root endpoint.
        near=[[] for i in range(n)]
        for a,b in self.E:
            near[a].append(b);near[b].append(a)
        Q=[0,1];par=[None]*n
        par[0]=par[1]=-1
        for i in Q:
            for j in near[i]:
                if par[j] is None:
                    par[j]=i;Q.append(j)
        check(len(Q)==n)
        twist=set()
        for i in self.singular:
            while par[i]!=-1:
                twist^={key(i,par[i])}
                i=par[i]
        self.twist=twist

    def lift(self):
        """Split the contracted vertex after reconstructing the rotation."""
        k=self.t+self.f
        R=[[None]*3 for i in range(2*k)]+[[]]
        # The triangle orders give the local orientations in the cubic dual.
        L=self.left
        for i,t in enumerate(self.ts):
            for j,(a,b) in enumerate(walk(t)):
                e=key(a,b)
                bit=int(e in self.twist)
                for s in [0,1]:
                    if e==(0,1):
                        R[2*i+s][j]=2*k
                    elif e in self.spike:
                        # Use the first half unswitched. The branch end lies
                        # on the x side of the oriented marked edge xy.
                        z=self.spike[e]
                        x,y=self.marks[z]
                        h=self.t+z
                        t0=L[x,y]
                        u,v=2*t0+s,2*L[y,x]+(s^bit)
                        t1=2*h+s
                        R[t1]=[u,t1^1,v]
                        R[2*i+s][j]=t1 if i==t0 else (t1^bit)
                    else:
                        R[2*i+s][j]=2*L[b,a]+(s^bit)
        a,b=L[0,1]*2,L[1,0]*2
        # Decide which of the two b lifts closes the face for endpoint 0.
        u,v=a,2*k
        R[-1]=[a,b,a+1,b+1]
        opp=None
        # Follow the next turn starting on z -> a until z is reached again.
        for _ in range(2*k*3):
            v,u=u,R[u][(R[u].index(v)+1)%3]
            if u==2*k:
                opp=v
                break
        check(opp in (b,b+1))
        R[-1]=[a,opp^1,a+1,opp]
        S=[r.copy() for r in R[:-1]]
        S.extend([[a,a+1,2*k+1],[b,b+1,2*k]])
        for v in (b,b+1):
            S[v][S[v].index(2*k)]=2*k+1
        return R,S

    def matchings(self):
        """Perfect matchings of the quotient dual avoiding all marked edges."""
        choices=[tuple(w for w in r if key(v,w) not in self.block)
                 for v,r in enumerate(self.adj)]
        active=[True]*self.t
        mate=[-1]*self.t
        def rec(n):
            if not n:
                yield tuple(mate)
                return
            best=4
            for v,r in enumerate(choices):
                if active[v]:
                    a=sum(active[w] for w in r)
                    if a<best:
                        u,best=v,a
                        if not a:return
            active[u]=False
            for w in choices[u]:
                if active[w]:
                    active[w]=False
                    mate[u]=w
                    mate[w]=u
                    yield from rec(n-2)
                    active[w]=True
            active[u]=True
        yield from rec(self.t)

    def accepts(self,mate):
        """Test all circuits other than the one containing the root."""
        checked=set()
        for s in range(self.t):
            if s in checked: continue
            u,v=-1,s
            odd=rev=root=False
            while v not in checked:
                checked.add(v)
                w=next(x for x in self.adj[v] if x!=u and x!=mate[v])
                e=self.pairs[key(v,w)]
                odd^=e not in self.spike
                rev^=e in self.twist
                root|=e==(0,1)
                u,v=v,w
            check(v==s)
            if not root and odd and not rev:
                return False
        return True

def girth6(r):
    for v in range(len(r)):
        paths={v:[]}; layer=[v]
        for step in range(2):
            nex=[]
            for i in layer:
                for j in r[i]:
                    if j in paths[i]:continue
                    if j in paths:return False
                    paths[j]=paths[i]+[i];nex.append(j)
            layer=nex
        if any(y in layer for x in layer for y in r[x]):return False
    return True

def trial(path,limit):
    bins=Counter()
    first={}
    for num,line in enumerate(open(path)):
        G=Sphere(line)
        if G.n>limit:continue
        r,y=G.lift()
        C=audit(r)
        weak=C['weak'] and C['genus']==1
        large=girth6(y)
        m=None
        for i,a in enumerate(G.matchings()):
            m='bad'
            if G.accepts(a):
                m='good'
                break
        code=(G.f,C['genus'],weak,large,m)
        bins[code]+=1
        first.setdefault(code,num)
        if not num:print(line,r,C,flush=True)
    for code,num in bins.items():
        print(code,num,'first',first[code])

if __name__=='__main__':
    trial(sys.argv[1],int(sys.argv[2]))
