"""Try alternative tight majority expressions for the same prescribed point."""
from wrank import *
from signals import bitvec,bitrows,median
import random

def alternatives(p,rounds=2,cap=18):
    q=p.q.tolist();n=len(q).bit_length()
    rc,(m,P,T)=fast(q)
    assert rc
    vertices={a:i for i,a in enumerate(P)}
    adj=[];full=[[] for _ in P];nt=0;F=[]
    axis=np.flatnonzero(p.V.any(0))
    pin=list(map(bitvec,M(n)[axis].T))
    size={};expr={};values=[]
    for i,prev in enumerate(T):
        if prev is None:x=pin[i];s=0;t=i
        else:
            x=median(*(F[j] for j in prev))
            s=1+sum(size[j,F[j]] for j in prev)
            t=tuple(expr[j,F[j]] for j in prev)
        F.append(x);size[i,x]=s;expr[i,x]=t;values.append([x])
        X,Y=P[i];mask=0
        for j in range(i):
            a,b=P[j]
            if (a^X).bit_count()!=(b^Y).bit_count():continue
            nt+=(mask&adj[j]).bit_count();mask|=1<<j
            full[i].append(j);full[j].append(i)
        adj.append(mask)
    print('triangles',nt,'axes',len(axis),'seconds',p.time(),flush=True)
    used=np.zeros(len(P),int);wants=random.Random(101)
    def accept(i,x,t,s):
        if s>450:return
        if (i,x) in expr:
            if s<size[i,x]:
                size[i,x]=s;expr[i,x]=t
            return
        if len(values[i])>=cap:return
        size[i,x]=s;expr[i,x]=t;values[i].append(x)
        # Cost of the new root tree without an external edge is in the old span,
        # since its children have already been checked in pairs.
        B=[(j,u) for j in full[i] for u in values[j]]
        if not B:return
        B.sort(key=lambda a:size[a])
        A=bitrows([x^u for j,u in B],len(axis)).astype(np.int64)
        c=0
        while len(p.N) and c<len(A):
            test=A[c:]@p.V[:,axis].T
            ids=np.flatnonzero(test.any(1))
            if not len(ids):break
            c+=int(ids[0]);j,u=B[c]
            g=graph(n,(t,expr[j,u]))
            if not p.include(g):
                p.include(graph(n,(t,t)))
                p.include(graph(n,(expr[j,u],expr[j,u])))
            c+=1
    for rep in range(rounds):
        added=len(expr)
        for i,(x,y) in enumerate(P):
            mask=0
            for j in full[i]:
                if j>=i:break
                a,b=P[j]
                z=mask&adj[j]
                mask|=1<<j
                while z:
                    r=z&-z;z-=r;k=r.bit_length()-1
                    u,v=P[k]
                    h=vertices[(median(x,a,u),median(y,b,v))]
                    if rep:
                        l=wants.choice(values[i]);g=wants.choice(values[j]);f=wants.choice(values[k])
                    else:l=F[i];g=F[j];f=F[k]
                    ref=median(l,g,f)
                    if ref==F[h] or (h,ref) in size:continue
                    tree=(expr[i,l],expr[j,g],expr[k,f])
                    accept(h,ref,tree,1+size[i,l]+size[j,g]+size[k,f])
                    if not len(p.N):return
        print('iteration',rep,'added',len(expr)-added,'total',len(expr),'sec',p.time(),flush=True)
        if len(expr)==added:break

def run(tag):
    p=Manager(tag)
    p.file=Path('tmp/trees_'+p.name+'.jsonl')
    if p.file.exists():
        for s in p.file.read_text().splitlines():p.include(json.loads(s),False)
    alternatives(p,3);p.show();p.finish()
if __name__=='__main__':run(sys.argv[1])
