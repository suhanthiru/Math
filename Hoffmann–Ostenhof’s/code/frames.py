"""Finite-field cubic graphs well beyond the short-cycle range.

Start at the coordinate frame of F_p^3. Ignore signs and order of the
three unit vectors. Keep one axis and replace the other two vectors x,y
by (x+y)/sqrt(2) and (x-y)/sqrt(2). This is in the spirit of the
Biggs-Hoare sextet construction. No isomorphism test or classification
of the resulting graphs is needed. All reported colorings are explicit.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random
import json

def require(c,*args):
    if not c:raise ValueError(args)

def frames(p):
    require(p>=7 and all(p%j for j in range(2,int(p**0.5)+1)),'prime')
    r=next(x for x in range(p) if 2*x*x%p==1)
    def norm(x):return min(x,tuple(-a%p for a in x))
    def nbr(t):
        for i in range(3):
            a,b=t[i-1],t[i-2]
            z=[norm(tuple((x+d*y)*r%p for x,y in zip(a,b))) for d in (1,-1)]
            yield tuple(sorted([t[i]]+z))
    origin=((0,0,1),(0,1,0),(1,0,0))
    L=[origin];pos={origin:0};A=[]
    for j,v in enumerate(L):
        U=[]
        for x in nbr(v):
            if x not in pos:pos[x]=len(L);L.append(x)
            U.append(pos[x])
        A.append(U)
    require(all(u not in N and len(set(N))==3 and all(u in A[v] for v in N)
                for u,N in enumerate(A)),'not cubic')
    return A

def girth(A,transitive=False):
    n=len(A);best=n+1;bip=True
    for root in range(1 if transitive else n):
        d=[-1]*n;d[root]=0;parent=[-1]*n;q=[root]
        for u in q:
            if root and 2*d[u]+1>=best:break
            for v in A[u]:
                if d[v]<0:
                    d[v]=d[u]+1;parent[v]=u;q.append(v)
                elif parent[u]!=v and parent[v]!=u:
                    if d[v]==d[u]:bip=False
                    best=min(best,d[u]+d[v]+1)
        if root==0:require(len(q)==n,'disconnected')
    return best,bip

def edges(A):
    return sorted((u,v) for u,U in enumerate(A) for v in U if u<v)

def pair(u,v):return (u,v) if u<v else (v,u)

def matching(A,rng):
    # Greedy matching, followed by augmenting paths. If this simple
    # search fails in a blossom, discard the sample and try again.
    n=len(A); seq=list(range(n));rng.shuffle(seq)
    B=[u.copy() for u in A]
    for t in B:rng.shuffle(t)
    m=[-1]*n
    for u in seq:
        if m[u]<0:
            for v in B[u]:
                if m[v]<0:
                    m[u]=v;m[v]=u;break
    parent=[-1]*n;marks=[0]*n
    for step,u in enumerate(seq,1):
        if m[u]>=0:continue
        marks[u]=step;q=[u];v=-1
        for w in q:
            for t in B[w]:
                if marks[t]==step:continue
                if m[t]<0:
                    parent[t]=w;v=t;break
                if marks[m[t]]!=step:
                    marks[t]=marks[m[t]]=step;parent[t]=w;q.append(m[t])
            if v>=0:break
        if v<0:return None
        while v!=-1:
            w=parent[v];before=m[w];m[w]=v;m[v]=w;v=before
    require(all(v>=0 and m[v]==u and v in A[u] for u,v in enumerate(m)),'matching')
    return m

def cycles(A,m):
    n=len(A);factor=[];comp=[-1]*n
    for u in range(n):
        if comp[u]!=-1:continue
        L=[];v=u;w=-1
        while comp[v]<0:
            comp[v]=len(factor)
            L.append(v)
            j=next(x for x in A[v] if x!=w and m[v]!=x)
            w,v=v,j
        require(v==u,'factor');factor.append(L)
    return comp,factor

def verify(n,E,f,hole=None):
    require(len(E)==len(f),'size')
    inc=[[] for _ in range(n)]
    for i,((u,v),s) in enumerate(zip(E,f)):
        require(s in ('0' if hole==i else '123'),'zero set',i)
        inc[u].append(s);inc[v].append(s)
    for u,t in enumerate(inc):
        require(len(t)==3 and (sorted(t)==list('123') or ('0' in t and len(set(t))==2)),u,t)

def witness(A,E,idx,m,C):
    f=['1']*len(E)
    for t in C:
        for i,a in enumerate(t):f[idx[pair(a,t[i-1])]]=str(2+i%2)
    verify(len(A),E,f)
    return ''.join(f)

def sample(p,limit,out):
    A=frames(p);n=len(A);E=edges(A);g,b=girth(A,True)
    idx={e:i for i,e in enumerate(E)}
    rng=Random(p);attempts=successful=0;found=[]
    targets=set(range(len(E)))
    while targets and attempts<limit:
        attempts+=1
        m=matching(A,rng)
        if m is None:continue
        comp,C=cycles(A,m)
        if any(len(t)%2 for t in C):continue
        successful+=1
        gains=[idx[u,v] for u,v in enumerate(m) if u<v and comp[u]==comp[v] and idx[u,v] in targets]
        if gains:
            f=witness(A,E,idx,m,C)
            found.append(f)
            targets.difference_update(gains)
    print('p',p,'n',n,'girth',g,'bip',b,'trials',attempts,'even',successful,
          'witnesses',len(found),'uncovered',len(targets),flush=True)
    if not targets:
        ans={'p':p,'n':n,'girth':g,'bipartite':b,'tries':attempts,'colorings':found}
        out.write_bytes((json.dumps(ans,indent=1)+'\n').encode('ascii'))
    return not targets

def check(data):
    # Replay does not invoke matching generation. For each target, use
    # the first suitable coloring and explicitly toggle a path.
    A=frames(data['p']);n=len(A);E=edges(A);idx={e:i for i,e in enumerate(E)}
    g,b=girth(A,n>5000)
    require((n,g,b)==(data['n'],data['girth'],data['bipartite']),'metadata')
    solved=set();h=sha256()
    for f in data['colorings']:
        verify(n,E,f)
        m=[next(v for v in U if f[idx[pair(u,v)]]=='1') for u,U in enumerate(A)]
        comp,C=cycles(A,m)
        pos=[0]*n
        for t in C:
            for i,u in enumerate(t):pos[u]=i
        for u,v in enumerate(m):
            if u>v or comp[u]!=comp[v]:continue
            j=idx[(u,v)]
            if j in solved:continue
            y=list(f);y[j]='0';t=C[comp[u]]
            a,b0=sorted([pos[u],pos[v]])
            for k in range(a,b0):
                i=idx[pair(t[k],t[k+1])]
                y[i]='2' if y[i]=='3' else '3'
            verify(n,E,y,j)
            h.update(f'{j} '.encode('ascii')+''.join(y).encode('ascii')+b'\n')
            solved.add(j)
    require(len(solved)==len(E),'coverage')
    print('verified',data['p'],n,g,b,len(solved),'deletion digest',h.hexdigest(),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--primes',nargs='+',type=int,default=[31,47])
    p.add_argument('--tries',type=int,default=1000)
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    for prime in a.primes:
        f=Path(f'certificates/frames_{prime}.json')
        if not a.replay:require(sample(prime,a.tries,f),'failed to cover at this trial limit')
        check(json.loads(f.read_text(encoding='ascii')))
if __name__=='__main__':main()
