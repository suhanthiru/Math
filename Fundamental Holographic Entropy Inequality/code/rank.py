"""Independent exact graph verifier and supporting-rank checker. Standard library only.
Small graphs are minimized by brute force, larger ones by integral blocking flows.
Terminals 0,...,n with n the purifier. Parallel edges allowed.
"""
from pathlib import Path
from itertools import combinations
from collections import deque
import json,sys,math
from verify import require

def subsets(n):
    return [sum(1<<x for x in sub) for k in range(1,n+1) for sub in combinations(range(n),k)]

def checked(g,n):
    m=g['vertices']
    require(type(m) is int and m>=n+1,'vertex count')
    for i,j,w in g['edges']:
        require(all(type(z) is int for z in [i,j,w]) and 0<=i<m and 0<=j<m and i!=j and w>=0,'edge')
    return m,g['edges']

def bruteforce(g,n):
    m,E=checked(g,n)
    def cut(z):return sum(w for i,j,w in E if (z>>i^z>>j)&1)
    return [min(cut(a+(k<<(n+1))) for k in range(1<<(m-n-1))) for a in subsets(n)]

def flowcut(g,n):
    m,E=checked(g,n)
    # Identify the two terminal classes with source and sink. Use a pair of
    # reverse residual arcs with equal initial capacity for each undirected edge.
    nb=m-n-1
    src,snk=nb,nb+1
    def solve(mask):
        node=[src if mask>>i&1 else snk for i in range(n+1)]+list(range(nb))
        adj=[[] for _ in range(nb+2)]
        dest=[];res=[]
        for u,v,w in E:
            a,b=node[u],node[v]
            if a!=b and w:
                adj[a].append(len(dest));adj[b].append(len(dest)+1)
                dest.extend((b,a));res.extend((w,w))
        total=0
        def push(i,f):
            if i==snk:return f
            while cursor[i]<len(adj[i]):
                r=adj[i][cursor[i]]
                j=dest[r]
                if res[r] and level[j]==level[i]+1:
                    a=push(j,min(f,res[r]))
                    if a:
                        res[r]-=a;res[r^1]+=a
                        return a
                cursor[i]+=1
            return 0
        top=1+sum(res)
        while True:
            level=[-1]*(nb+2)
            level[src]=0
            order=[src]
            for i in order:
                for r in adj[i]:
                    j=dest[r]
                    if level[j]<0 and res[r]>0:
                        level[j]=level[i]+1
                        order.append(j)
            if level[snk]<0:break
            cursor=[0]*(nb+2)
            while True:
                aug=push(src,top)
                if not aug:break
                total+=aug
        # Verify a primal and a dual witness without relying on the solver's stop.
        net=[0]*(nb+2); idx=0; capacity=0
        for u,v,w in E:
            a,b=node[u],node[v]
            if a==b or w==0:continue
            f=w-res[idx]
            require(-w<=f<=w and w+f==res[idx+1],'flow capacity')
            idx+=2
            net[a]+=f;net[b]-=f
            if (level[a]>=0)!=(level[b]>=0):capacity+=w
        require(net==[0]*nb+[capacity,-capacity] and total==capacity,'cut/flow mismatch')
        return capacity
    return list(map(solve,subsets(n)))

def entropy(g,n):
    if g['vertices']<=n+5:return bruteforce(g,n)
    return flowcut(g,n)

def basis(rows,prime=1000003):
    # Return indices of independent rows and the corresponding pivot columns.
    require(prime>=2 and all(prime%i for i in range(2,math.isqrt(prime)+1)),'composite')
    pivots={}
    keep=[]
    for i,row in enumerate(rows):
        v=[x%prime for x in row]
        for j,w in pivots.items():
            if v[j]:
                b=v[j]
                v=[(x-b*y)%prime for x,y in zip(v,w,strict=True)]
        if any(v):
            k=next(k for k,y in enumerate(v) if y)
            pivots[k]=[y*pow(v[k],-1,prime)%prime for y in v]
            keep.append(i)
    return keep,list(pivots)

def check(graphs,n,v,dual=True):
    d=2**n-1
    require(len(v)==d and math.gcd(*v)==1,'normal')
    R=[entropy(g,n) for g in graphs]
    for j,(g,r) in enumerate(zip(graphs,R)):
        require(len(r)==d and sum(a*x for a,x in zip(v,r))==0,f'not tight {j}')
        if dual and g['vertices']<=n+5:
            require(flowcut(g,n)==r,'small graph disagreement')
    for p in (1000003,1000033):
        I,J=basis(R,p)
        require(len(I)==d-1,'insufficient rank '+str(len(I)))
    return R

def main():
    from encode import vector
    q=Path('records/F7.txt').read_text().strip()
    v=vector(7,q)
    for j in [1,2]:
        f=f'F7_tight_{j}.json'
        path=Path('certificates')/f
        if not path.exists():
            path.write_bytes((Path("sources/hip/certificates/graphs")/f).read_bytes())
        a=json.loads(path.read_text())
        require(a['parties']==7 and len(a['graphs'])==126,'count')
        R=check(a['graphs'],7,v)
        print(f,len(R),'tight graphs, rank 126 mod 1000003 and 1000033',flush=True)
        (Path('records')/f'F7_entropy_{j}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':main()
