"""Check a high-girth cycle permutation example and all 1,824 deletion flows."""
from pathlib import Path
import json
from frames import girth
from flows import valid

def require(ok,*where):
    if not ok:raise ValueError(where)

def base(P):
    n=len(P)
    require(sorted(P)==list(range(n)) and n%2==0)
    return [(u,v) for j,a in enumerate(P) for u,v in
            [(j,(j+1)%n),(n+j,n+(j+1)%n),(j,n+a)]]

def matrix(n,E,W,z,m):
    a=[[int(i==j) for j in range(n)] for i in range(n)]
    for (u,v),w in zip(E,W,strict=True):
        a[u][v]=-pow(z,w,m)%m
        a[v][u]=-pow(z,-w,m)%m
    return a

def det(A,q,minor=False):
    n=len(A)-int(minor)
    h=1
    for i in range(n):
        k=next((j for j in range(i,n) if A[j][i]%q),None)
        if k is None:return 0
        if k!=i:h=-h;A[k],A[i]=A[i],A[k]
        a=A[i][i];h=h*a%q;b=pow(a,-1,q)
        for j in range(i+1,n):
            if A[j][i]:
                t=b*A[j][i]%q
                for r in range(i,n):A[j][r]=(A[j][r]-t*A[i][r])%q
    return h

def exact_minor():
    E=base([0,1,2,3,5,4])
    A=matrix(12,E,[0]*18,1,191)
    # The first cofactor in the paper deletes the last coordinate.
    B=[[-1 if t==190 else t for t in r[:-1]] for r in A[:-1]]
    # Sum over permutations of the remaining columns by subset recursion.
    d={0:1}
    for row in B:
        new={}
        for m,x in d.items():
            for j,t in enumerate(row):
                if t==0 or m>>j&1:continue
                key=m|(1<<j)
                new[key]=new.get(key,0)+x*t*(-1)**((m>>j).bit_count())
        d=new
    require(d=={2047:-4},d)
    print("Six-circuit example, cofactor",d[2047])

def main():
    exact_minor()
    data=json.loads(Path('certificates/permutation_lift.json').read_bytes())
    P,W,p=data['P'],data['w'],data['p']
    require(len(P)==32 and p==19 and len(W)==96 and all(0<=w<p for w in W))
    E=base(P);n=len(P)*2
    q=191
    require(all(q%i for i in range(2,14)) and pow(5,19,q)==1)
    # A rank lower bound over F_191 is also a lower bound over Q.
    z=[det(matrix(n,E,W,pow(5,i,q),q),q,minor=i==0) for i in range(p)]
    require(all(z),z)
    print("Cofactor at 1, determinants at the other 18 roots modulo 191",z)
    N=p*n
    edges=[(p*u+j,p*v+(j+w)%p) for (u,v),w in zip(E,W) for j in range(p)]
    index={(u,v):i for i,(u,v) in enumerate(edges)}
    index.update({(v,u):i for i,(u,v) in enumerate(edges)})
    A=[[] for _ in range(N)]
    for u,v in edges:
        A[u].append(v);A[v].append(u)
    require(len(index)==3*N and all(len(set(t))==3 for t in A))
    g,bip=girth(A);require(g>=14 and not bip,g,bip)
    print("Vertices",N,"girth",g,"bipartite",bip)
    first=[3]*len(edges)
    for r in [0,1]:
        u=p*32*r
        vertices=set()
        for j in range(32*p):
            require(u not in vertices)
            vertices.add(u)
            i=(3*(u//p%32)+r)*p+u%p
            require(edges[i][0]==u)
            first[i]=1+j%2
            u=edges[i][1]
        require(u==p*32*r and len(vertices)==32*p)
    require(valid(N,edges,first))
    k=p*sum((i+v)%2 for i,v in enumerate(P))
    print("Same-sign counts for this factor",sorted([k,N//2-k]))
    moves={(u,v):w for (u,v),w in zip(E,W)}
    moves.update({(v,u):-w for (u,v),w in zip(E,W)})
    done=set()
    for H in data['witnesses']:
        require(sorted(H)==list(range(n)))
        path=[];trace=[];i=0
        for _ in range(p):
            for u,v in zip(H,H[1:]+H[:1]):
                a=p*u+i
                i=(i+moves[u,v])%p
                path.append(a);trace.append(index[a,p*v+i])
        require(i==0 and sorted(path)==list(range(N)))
        pos={v:j for j,v in enumerate(path)}
        colors=[3]*len(edges)
        for j,h in enumerate(trace):colors[h]=1+j%2
        require(valid(N,edges,colors))
        for h,(u,v) in enumerate(edges):
            if h in done or colors[h]!=3:continue
            x=colors.copy();x[h]=0
            lo,hi=sorted([pos[u],pos[v]])
            for j in trace[lo:hi]:x[j]^=3
            require(valid(N,edges,x,h),h)
            done.add(h)
    require(len(done)==len(edges))
    print("Hamiltonian witnesses",len(data['witnesses']),"single deletions",len(done))
if __name__=='__main__':main()
