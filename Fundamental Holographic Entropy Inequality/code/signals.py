"""Generate tight graph entropy vectors from admissible majority trees."""
from tightrank import *
from closure import closure,dec
import random
def bitrows(z,d):
    return np.unpackbits(np.frombuffer(b''.join(v.to_bytes((d+7)//8,'little') for v in z),np.uint8).reshape(len(z),-1),
                         axis=1,bitorder='little')[:,:d].astype(np.int16)
def bitvec(a):return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
def median(a,b,c):return (a&b)|(b&c)|(a&c)
def base(q,limit=8000):
    n,L,R=terms(q)
    d=len(q)
    rc,(size,P,parents)=closure(q,limit)
    assert rc
    controls=M(n)
    pin=[bitvec(w) for w in controls.T]
    F=[]
    for i,prev in enumerate(parents):
        if prev is None:F.append(pin[i])
        else:F.append(median(*(F[k] for k in prev)))
    D={p:i for i,p in enumerate(P)}
    es=[];ts=[];adj=[]
    for i,(x,y) in enumerate(P):
        mask=0
        for j in range(i):
            a,b=P[j]
            if (x^a).bit_count()!=(y^b).bit_count():continue
            es.append((i,j))
            common=mask&adj[j]
            mask|=1<<j
            while common:
                k=(common&-common).bit_length()-1;common&=common-1
                c,d=P[k]
                z=D[(median(x,a,c),median(y,b,d))]
                ts.append((i,j,k,z))
        adj.append(mask)
    return F,parents,es,ts
def spread(q,rounds=8,cap=24,seed=0):
    t=time.monotonic();rng=random.Random(seed)
    d=len(q)
    F,parents,es,ts=base(q)
    print('base',len(F),'E',len(es),'triples',len(ts),'sec',time.monotonic()-t,flush=True)
    lo=F.copy();hi=F.copy()
    def bit_or(arr):
        z=0
        for x in arr:z|=x
        return z
    while True:
        c=0
        for i,j,k,z in ts:
            a,b=median(lo[i],lo[j],lo[k]),median(hi[i],hi[j],hi[k])
            if a&lo[z]!=lo[z] or b|hi[z]!=hi[z]:
                lo[z]&=a;hi[z]|=b;c+=1
        if c==0:break
    variable=bit_or(x^y for x,y in zip(lo,hi))
    print('flexible',variable.bit_count(),'out of',q.count(0),flush=True)
    A=[[x] for x in F]
    size={};trees={}
    for x,p in zip(F,parents):
        trees[x]=tuple(F[k] for k in p) if p else None
        size[x]=sum(size[F[k]] for k in p)+1 if p else 0
    rows={}
    old=0
    for step in range(rounds+1):
        for i,j in es:
            for a in A[i]:
                for b in A[j]:
                    h=a^b
                    if h not in rows or size[a]+size[b]<size[rows[h][0]]+size[rows[h][1]]:
                        rows[h]=(a,b)
            if len(rows)>35000:
                vals=list(rows)
                sel=pick(bitrows(vals,d))
                rows={vals[k]:rows[vals[k]] for k in sel}
        r=bitrows(list(rows),d)
        assert not (r@np.asarray(q)).any()
        print(step,'signals',sum(map(len,A)),len(rows),'rank',rank(r),'sec',time.monotonic()-t,flush=True)
        if step==rounds or rank(r)>=d-1:break
        rng.shuffle(ts);added=0
        for i,j,k,z in ts:
            if lo[z]==hi[z]:continue
            for _ in range(1 if step==0 else 3):
                a,b,c=rng.choice(A[i]),rng.choice(A[j]),rng.choice(A[k])
                v=median(a,b,c)
                s=size[a]+size[b]+size[c]+1
                if v not in trees or s<size[v]:
                    if s>10000:continue
                    trees[v]=(a,b,c);size[v]=s
                    if len(A[z])<cap and v not in A[z]:
                        A[z].append(v);added+=1
        if not added:rounds=step+1
        if sum(map(len,A))==old:break
        old=sum(map(len,A))
    return rows,trees,F
if __name__=='__main__':
    for tag in sys.argv[1:]:
        if tag=='orig':
            q=hipvec('F7')
        else:q=read('tmp/comp'+tag+'.json.gz')['vector']
        rows,T,F=spread(q,rounds=4,cap=9)
        R=bitrows(list(rows),len(q));np.save('tmp/signals_'+tag+'.npy',compact(R))
