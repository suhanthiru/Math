"""Test proper four-colorings with one through-vertex on exceptional centers.

Each certificate uses all six unordered pairs of colors twice each,
with edge disjoint connector forests. No LP solver is required.
"""
import gzip,json,sys,time
from collections import Counter
from itertools import combinations
from pathlib import Path
from forest_union import require,connect,naive_check
from center_aux import decode

def shore(E,n,w):
    G=[[] for _ in range(n)]
    for a,b in E:
        if w not in (a,b):
            G[a].append(b);G[b].append(a)
    queue=[int(w==0)];color={queue[0]:0}
    for a in queue:
        for b in G[a]:
            if b not in color:queue.append(b);color[b]=1-color[a]
            if color[a]==color[b]:return None
    require(len(color)==n-1)
    inc=[[i for i,(a,b) in enumerate(E) if w in (a,b) and color[w^a^b]==t] for t in range(2)]
    require(list(map(len,inc))==[2,2])
    return inc

def colorings(n,E,w,inc,flip):
    color=[-1]*len(E)
    avail=[15]*n
    avail[w]=0
    for s,P in enumerate(inc):
        for j,e in enumerate(P):
            z=j^(s*flip)
            a,b=E[e]
            color[e]=z;avail[w^a^b]^=1<<z
    def proc(remaining):
        if not remaining:
            yield tuple(color);return
        size=5;e=-1
        for i in remaining:
            a,b=E[i]
            k=(avail[a]&avail[b]).bit_count()
            if k<size:
                e=i;size=k
                if not size:return
        a,b=E[e]
        U=avail[a]&avail[b]
        while U:
            z=U&-U;U-=z
            color[e]=z.bit_length()-1
            avail[a]^=z;avail[b]^=z
            yield from proc([i for i in remaining if i!=e])
            avail[a]^=z;avail[b]^=z
        color[e]=-1
    yield from proc([i for i,v in enumerate(color) if v<0])

def pairs(labels):
    return [sum(1<<e for e,c in enumerate(labels) if c in P)
            for P in combinations(range(4),2) for _ in range(2)]

def solution(n,E,w,inc,t):
    for k,C in enumerate(colorings(n,E,w,inc,t)):
        F=pairs(C)
        J,o=connect(n,E,F)
        if J is not None:return (list(C),J),k+1
    return None,0

def verify(n,E,w,rows):
    require(len(rows)==2)
    owned=[]
    for C,J in rows:
        require(len(C)==2*n and all(type(x) is int and 0<=x<4 for x in C))
        require(len(J)==12 and all(type(x) is int for x in J))
        for v in range(n):
            ports=[i for i,e in enumerate(E) if v in e]
            require(len(ports)==4)
            t=Counter(C[i] for i in ports)
            if w==v:
                require(sorted(t.values())==[2,2] and len(ports)==4)
                owned.append(tuple(i for i in ports if C[i]==C[ports[0]]))
            else:require(len(t)==4)
        F=pairs(C)
        naive_check(n,E,F,J)
        for i in range(2*n):
            require(sum((f>>i&1)+2*(j>>i&1) for f,j in zip(F,J))<=8)
        for f in F:
            d=[0]*n
            for k,(a,b) in enumerate(E):
                if f>>k&1:d[a]+=1;d[b]+=1
            require(all(a%2==0 for a in d))
    require(len(set(owned))==2,'pairing independence')

def exceptions(n):
    # The independently checked exceptional stream has original graph indices.
    path=Path(f'cert/center{n}.txt.gz')
    with open(f'.work/prime{n}.g6','rb') as graphs,gzip.open(path,'rb') as cert:
        for num,S in enumerate(cert):
            G=next(graphs)
            if S.strip()==b'0':yield num,decode(G,n)
        require(not graphs.read(1))

def tests(n=15,check=False):
    filename=f'cert/split_color{n}.jsonl.gz'
    if check:
        with gzip.open(filename,'rb') as src:
            data={j:(w,t) for j,w,t in map(json.loads,src)}
    else:data={}
    counts=Counter();seen=0;t0=time.perf_counter();mx=0
    for idx,E in exceptions(n):
        counts['exceptions']+=1
        A=[(w,S) for w in range(n) if (S:=shore(E,n,w)) is not None]
        if not A:continue
        counts['obstructions']+=1
        if not check:
            for w,S in A:
                X=[solution(n,E,w,S,t) for t in (0,1)]
                if all(z for z,m in X):
                    mx=max(mx,max(m for z,m in X))
                    data[idx]=(w,[z for z,m in X])
                    break
        if idx in data:
            w,rows=data[idx];verify(n,E,w,rows)
            counts['packed_twice']+=1
            seen+=1
        if seen%200==0 and not check:print('progress',idx,counts,round(time.perf_counter()-t0,2))
    require(seen==len(data))
    if not check:
        with open(filename,'wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as dest:
            for idx,(w,T) in data.items():dest.write((json.dumps([idx,w,T],separators=(',',':'))+'\n').encode('ascii'))
    print('SPLIT_COLOR_OK' if check else 'SPLIT_COLOR',n,dict(counts),'max tries',mx,'seconds',round(time.perf_counter()-t0,3))
if __name__=='__main__':tests(int(sys.argv[1]),'--check' in sys.argv)
