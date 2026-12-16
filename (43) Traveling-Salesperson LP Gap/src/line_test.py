"""Exercise and save the constructive line-graph proof on cubic graphs.

--check only uses standard-library graph, parity and integer computations.
Store one example per case and input type. Check every generated distribution.
"""
from itertools import combinations
from pathlib import Path
from collections import Counter,defaultdict
import json,sys,argparse,time,gzip

def require(b,*msg):
    if not b:raise ValueError(msg)

def verify(E,p,rows):
    n=len(E)
    H=[]
    for v in range(2*n//3):
        t=[i for i,e in enumerate(E) if v in e]
        require(len(t)==3)
        H.extend(combinations(t,2))
    stars=[[a for a,e in enumerate(H) if i in e] for i in range(n)]
    require(len(set(E))==n and len(set(H))==2*n and all(len(x)==4 for x in stars))
    pairs=[]
    for a,b,c,d in stars:
        pairs.append({0:3,2**a+2**b+2**c+2**d:3,
                      2**a+2**b:0,2**c+2**d:0,2**a+2**c:1,2**b+2**d:1,
                      2**a+2**d:2,2**b+2**c:2})
    incident=[sum(1<<i for i in y) for y in stars]
    inside=(1<<len(H))-1 if p<0 else (1<<len(H))-1-incident[p]
    loads=[0]*len(H)
    W=0
    laws=[Counter() for j in range(n)]
    reach=[1<<j for j in range(n)]
    sides=[(1<<a)|(1<<b) for a,b in H]
    for w,f,b in rows:
        require(type(w)==int and w>0 and not b&f and 0<=f<1<<len(H) and not b&~inside)
        W+=w
        for i,st in enumerate(incident):
            require((f&st) in pairs[i],'parity',i)
            laws[i][f&st]+=w
        mask=(f|b)&inside
        for i,e in enumerate(H):
            loads[i]+=w*(((f>>i)&1)+2*((b>>i)&1))
        seen=todo=1 if p!=0 else 2
        while todo:
            u=(todo&-todo).bit_length()-1;todo^=1<<u
            for e in stars[u]:
                if mask>>e&1:
                    todo|=sides[e]&~seen
                    seen|=sides[e]
        require(seen==(1<<n)-1-(1<<p if p>=0 else 0),'connectivity',p,w,f,b)
    require(W>0 and all(3*a<=2*W for a in loads),W,loads)
    heavy=[]
    for j,law in enumerate(laws):
        counts=[0]*4
        for z,w in sorted(law.items()):
            require(law[z^incident[j]]==w)
            counts[pairs[j][z]]+=6*w
        c=[a//W for a in counts]
        require(all(a%W==0 for a in counts),'nonintegral',counts,W)
        require(c==[2,2,2,0] or sorted(c)==[1,1,1,3] and c[3]==1,'law',j,c)
        heavy.append(None if c[3]==0 else c.index(3))
    return heavy

def decode(n,line):
    require(n==line[0]-63)
    bits=iter((x>>b)&1 for x in (j-63 for j in line.strip()[1:]) for b in range(5,-1,-1))
    return sorted((a,b) for b in range(n) for a in range(b) if next(bits))

def cubic(n):
    st=Path(f'data/supports/{n//2}_{n}.g6')
    with st.open('rb') as f:
        for i,line in enumerate(f):
            E=decode(n,line)
            masks=[sum(1<<j for j,e in enumerate(E) if v in e) for v in range(n)]
            cut=0
            for j in range(1,1<<(n-1)):
                cut^=masks[(j&-j).bit_length()-1]
                if cut.bit_count()<3:break
            else:yield (i,E)

def ladders(n):
    require(n%2==0)
    r=n//2
    for twist in [0,1]:
        E=[(i,i+r) for i in range(r)]+[(i,i+1) for s in [0,r] for i in range(s,s+r-1)]
        E+= [(0,r-1),(r,n-1)] if not twist else [(r-1,r),(0,n-1)]
        yield ('twist' if twist else 'prism'),sorted(E)

def tests(n,seq,save,mode,limit,seed):
    from line import graph,shape,walks,edge_list
    tally=Counter();mx=0;cnt=0
    t0=time.perf_counter()
    for i,E in seq:
        if limit and cnt>=limit:break
        cnt+=1
        G=graph(n,E)
        require(edge_list(G)==tuple(E))
        for p in range(-1,len(E)):
            P=E[p] if p>=0 else None
            kind,R=shape(G,P)
            if mode=='ladders' and p>=0 and p!=E.index((0,n//2)):continue
            batch=[0] if p<0 else [0,1,-1,2] if kind=='twist' else [0,1,-1]
            labels={}
            for m in batch:
                try:
                    rows=walks(G,P,m,seed)
                    heavy=verify(E,p,rows)
                    if not m:require(not any(a is not None for a in heavy))
                    else:
                        require(heavy[p] is not None)
                        labels[m]=heavy[p]
                        extra={k:z for k,z in enumerate(heavy) if k!=p and z is not None}
                        if kind=='twist' and m in (1,-1):
                            require(len(extra)==1 and 0 not in extra.values())
                            if m==1:previous=extra
                            else:require(set(extra)==set(previous) and extra!=previous)
                        else:require(not extra)
                    if (kind,m) not in save or (kind=='twist' and n==12):
                        save[kind,m]=dict(n=n,E=E,p=p,kind=kind,mode=m,heavy=heavy,rows=rows)
                    mx=max(mx,len(rows));tally[kind]+=1
                except Exception as ex:
                    raise RuntimeError((n,i,p,E,kind,R,m)) from ex
            if p>=0:
                require({labels[1],labels[-1]}=={1,2},kind,p,labels)
                if 2 in labels:require(labels[2]==0)
    print('LINES',mode,n,cnt,'laws',sum(tally.values()),dict(tally),'max terms',mx,
          'seconds',round(time.perf_counter()-t0,2),flush=True)

def check(file):
    with gzip.open(file,'rt') as f:
        count=0
        for line in f:
            d=json.loads(line)
            require(d['heavy']==verify(list(map(tuple,d['E'])),d['p'],d['rows']))
            count+=1
    print('INDEPENDENT LOCAL CHECK',count,flush=True)

if __name__=='__main__':
    t=argparse.ArgumentParser()
    t.add_argument('orders',nargs='*',type=int)
    t.add_argument('--limit',type=int)
    t.add_argument('--ladders',nargs='+',type=int,default=[])
    t.add_argument('--seed',type=int,default=0)
    t.add_argument('--check',action='store_true')
    t.add_argument('--file',default='cert/line_examples.jsonl.gz')
    a=t.parse_args()
    if not a.check:
        save={}
        for n in a.ladders:tests(n,ladders(n),save,'ladders',None,a.seed)
        for n in a.orders:tests(n,cubic(n),save,'cubic',a.limit,a.seed)
        with open(a.file,'wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as f:
            for key,d in sorted(save.items()):
                f.write((json.dumps(d,separators=(',',':'))+'\n').encode('ascii'))
    check(a.file)
