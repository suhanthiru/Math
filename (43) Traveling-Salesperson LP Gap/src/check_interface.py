"""Independent exact verifier for the degree-three boundary tests.
No imports from the search. Python 3.10+ and the standard library suffice.
"""
import argparse,hashlib,json,collections,math
from pathlib import Path
def verify(prop,*why):
    if not prop:raise ValueError(why)
def integer(x):return type(x)==int

def cut_check(n,d,E):
    cap=[{} for _ in range(n)]
    for i,j,k in E:
        verify(all(integer(a) for a in (i,j,k)) and 0<=i<j<n and 0<k<=d and j not in cap[i])
        cap[i][j]=cap[j][i]=k
    verify(all(sum(z.values())==2*d for z in cap))
    # Integral 0--j flows of 2d in symmetric capacities certify every cut.
    for t in range(1,n):
        C=[x.copy() for x in cap]
        total=0
        while total<2*d:
            pred={0:None};queue=[0]
            for a in queue:
                for b,k in C[a].items():
                    if k and b not in pred:
                        pred[b]=a;queue.append(b)
                if t in pred:break
            verify(t in pred,'violated cut',list(pred))
            u=t;z=2*d-total
            while u:
                p=pred[u];z=min(z,C[p][u]);u=p
            total+=z;u=t
            while u:
                p=pred[u];C[p][u]-=z;C[u][p]+=z;u=p
    return [v for v in range(n) if len(cap[v])==3]

def theta(C):
    n,h=C['n'],C['h'];paths=C['paths']
    verify(h==64 and n==3*h+3 and C['den']==2 and len(paths)==3)
    verify(sorted(sum(paths,[]))==list(range(n)) and all(len(p)==h+1 for p in paths))
    edges={(a,b):w for a,b,w in C['x']}
    want={tuple(sorted([a,b])):2 for p in paths for a,b in zip(p,p[1:])}
    for j in (0,h):
        for i in range(3):
            want[tuple(sorted((paths[i][j],paths[i-1][j])))]=1
    verify(edges==want)
    # Collapse the two triples at the ends. Compute the metric by BFS.
    collapsed=list(range(n))
    for i in (0,-1):
        for p in paths:collapsed[p[i]]=paths[0][i]
    adj=[set() for a in range(n)]
    for a,b in edges:
        a,b=collapsed[a],collapsed[b]
        if a!=b:adj[a].add(b);adj[b].add(a)
    dist=[]
    for i in range(n):
        st=collapsed[i];L={st:0};todo=[st]
        for a in todo:
            for b in adj[a]:
                if b not in L:L[b]=L[a]+1;todo.append(b)
        dist.append([8*n*L[collapsed[j]]+int(i!=j) for j in range(n)])
    # Dual: 1/2 per singleton and 8n/(h-1) per nonempty arm interval.
    # The latter count is h for each interior point minus its square
    # correction, evaluated by the difference in positions modulo h.
    coords=[[0]*n for p in paths]
    for j,p in enumerate(paths):
        for k,a in enumerate(p):coords[j][a]=k%h
    for i in range(n):
        for j in range(i):
            diff=[abs(v[i]-v[j]) for v in coords]
            count=sum(r*(h-r) for r in diff)
            verify((dist[i][j]-1)*(h-1)>=8*n*count and dist[i][j]==dist[j][i])
    verify(2*C['LP']==sum(w*dist[i][j] for i,j,w in C['x'])==2*(n+8*n*3*h))
    # Tour lower bound. At most one missing edge per arm, each even
    # arm costs at least 2(h-1), the number of odd arms is even.
    lower=min(j*h+(3-j)*2*(h-1) for j in (0,2))
    order=paths[0]+[paths[1][-1],paths[2][-1]]+paths[1][-2::-1]+paths[2][:-1]
    verify(sorted(order)==list(range(n)))
    verify(C['tour']==sum(dist[v][order[i-1]] for i,v in enumerate(order))==lower*8*n+n)
    g=math.gcd(C['tour'],C['LP'])
    print('CONTROL_METRIC_OK',n,'LP',C['LP'],'tour',C['tour'],'gap',str(C['tour']//g)+'/'+str(C['LP']//g))

def check_negative(n,v,E,sets,quota,d,prices,T):
    # GF(2) elimination with four right-hand sides. This test uses no
    # tree cycle generators and computes the connector weight by Prim.
    m=len(E);A=[]
    for a in range(n):
        if a==v:continue
        lhs=sum(1<<j for j,(i,k,w) in enumerate(E) if i==a or k==a)
        rhs=sum(1<<j for j,F in enumerate(sets) if a in F)
        A.append([lhs,rhs])
    pivots=[];free=[]
    for j in range(m):
        k=len(pivots)
        row=next((l for l in range(k,len(A)) if A[l][0]&(1<<j)),None)
        if row is None:free.append(j);continue
        A[row],A[k]=A[k],A[row]
        for i,b in enumerate(A):
            if i!=k and b[0]&(1<<j):
                b[0]^=A[k][0];b[1]^=A[k][1]
        pivots.append(j)
    verify(len(pivots)==n-2 and A[-1]==[0,0])
    need=sum(q*w for q,w in zip(quota,prices[m:]))+sum(8*w*t for (i,j,w),t in zip(E,prices))
    verify(need<6*d*T)
    for tag in range(4):
        if not quota[tag]:continue
        for mask in range(1<<len(free)):
            f=sum(((mask>>i)&1)<<j for i,j in enumerate(free))
            f+=sum((((a&f).bit_count()^(b>>tag))&1)<<p for p,(a,b) in zip(pivots,A))
            total=prices[m+tag]
            W=[]
            for j,(a,b,w) in enumerate(E):
                use=1 if f>>j&1 else 2 if w==d else 0
                total+=use*prices[j]
                W.append((a,b,0 if use else 2*prices[j]))
            if total<T:
                reach={E[0][0]}
                while len(reach)<n-1 and total<T:
                    price,a,b=min((z,a,b) for a,b,z in W if (a in reach)!=(b in reach))
                    total+=price;reach.update([a,b])
            verify(total>=T,'invalid obstruction',v,tag,f)
    return need

def law(C,v,row,mode):
    n,d=C['n'],C['den']
    star=[];E=[]
    for i,j,w in C['x']:
        if v==i or v==j:star.append((i if v==j else j,w))
        else:E.append((i,j,w))
    sets=[set()]+[set(a for j,(a,_) in enumerate(star) if j!=k) for k in range(3)]
    target=[dict(clip=min(6*w,4*d),flat=min(8*w,4*d),thin=4*w)[mode] for i,w in star]
    mass=6*d
    verify(sum(target)%2==0)
    quota=[mass-sum(target)//2]+[sum(target)//2-p for p in target]
    verify(min(quota)>=0 and sum(quota)==mass)
    verify(all(sum(q for q,Z in zip(quota,sets) if u in Z)==p<=8*w for p,(u,w) in zip(target,star)))
    # Check the elementary attachment constraints including any unit.
    if any(z==d for a,z in star):
        verify(all(z<d or p==4*d for (a,z),p in zip(star,target)))
    verify(sum(8*w-p for p,(a,w) in zip(target,star))>=2*quota[0])
    T=row['scale'];m=len(E)
    verify(integer(T) and T>0 and integer(row['v']) and row['v']==v)
    verify(('law' in row)!=('dual' in row))
    if 'dual' in row:
        prices=row['dual']
        verify(len(prices)==m+4 and all(integer(t) and t>=0 for t in prices))
        z=check_negative(n,v,E,sets,quota,d,prices,T)
        print('OBSTRUCTION_OK',C['id'],v,'dual bound',z,'required',6*d*T,flush=True)
        return 0
    counts=[0]*m;tot=[0]*4
    for weight,k,f,b in row['law']:
        verify(all(integer(a) for a in (weight,k,f,b)) and weight>0 and 0<=k<4)
        verify(0<=f<1<<m and 0<=b<1<<m and not (f&b))
        L=[[] for _ in range(n)]
        for j,(a,r,w) in enumerate(E):
            copies=(f>>j&1)+2*(b>>j&1)
            verify(copies>0 or w<d)
            counts[j]+=copies*weight
            L[a].extend([r]*copies);L[r].extend([a]*copies)
        verify({i for i,s in enumerate(L) if len(s)%2}==sets[k])
        reach={E[0][0]};q=list(reach)
        for x in q:
            for y in L[x]:
                if y not in reach:reach.add(y);q.append(y)
        verify(len(reach)==n-1 and v not in reach,'connectivity')
        tot[k]+=weight
    verify(tot==[T*z for z in quota])
    verify(all(k<=8*T*w for k,(_,_,w) in zip(counts,E)))
    return len(row['law'])

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--control',action='store_true')
    p.add_argument('--mode',choices=['clip','thin','flat'],default='clip')
    p.add_argument('--parts',type=int,default=1)
    p.add_argument('--part',type=int)
    p.add_argument('--out',type=Path,default=Path('cert/interface'))
    a=p.parse_args()
    key='control' if a.control else 'test'
    data=Path('data/interface/'+key+'.jsonl').read_bytes()
    digest=hashlib.sha256(data).hexdigest()
    verify(digest==('e2b129695b640e8d25408ffc12700d109ded0cc8d0e036877900a760c79c7503' if a.control else '43c8a70052a9215c440696b2835c306f0e150fd10ae921a993cac694e0b3c7c7'))
    lines=data.splitlines();seen=set();negative=cases=terms=0
    verify(1<=a.parts<=len(lines))
    for h in range(a.parts) if a.part is None else [a.part]:
        verify(0<=h<a.parts)
        path=a.out/f'{key}-{a.mode}-{h:03d}of{a.parts:03d}.jsonl'
        with path.open() as f:
            sha,program,mode,part,parts=json.loads(next(f))
            verify((sha,mode,part,parts)==(digest,a.mode,h,a.parts))
            for k in range(h,len(lines),a.parts):
                i,name,rows=json.loads(next(f))
                x=json.loads(lines[k]);n=x['n']
                verify(integer(i) and i==k and x['id']==name and i not in seen)
                seen.add(i)
                verify(cut_check(n,x['den'],x['x'])==x['ports'] and len(rows)==len(x['ports']))
                if x['id']=='theta-64':theta(x)
                for v,r in zip(x['ports'],rows):
                    count=law(x,v,r,a.mode)
                    cases+=1;terms+=count;negative+=count==0
            verify(f.read()=='')
    if a.part is None:
        verify(len(seen)==len(lines) and cases==(37 if a.control else 5160))
    print('INTERFACE_OK',key,a.mode,'points',len(seen),'queries',cases,'negative',negative,'terms',terms,flush=True)
if __name__=='__main__':main()
