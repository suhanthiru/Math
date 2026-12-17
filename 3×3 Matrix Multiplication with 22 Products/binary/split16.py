"""Optimal split in the 2 by 3 by 3 tensor with two high first factors."""
from geo import *
from functools import cache
def apply(x,u):
    z=0
    for i in bits(u):z^=x[i]
    return z
def setup(d,e,z,w):
    a=(0,1,2);b=(0,4^(2*d),2);c=(4,2^(4*d))
    f=(z,0,w);g=(4^e,0,1)
    to={z:4,w:1^(4*e),z^w:5^(4*e)}
    for A,B,C in [(a,b,c),(f,g,(to[1],to[2]))]:
        yield A,B,C
def columns(b):return tuple((b>>(3*i))&7 for i in range(3))
def xx(u,b):return ((b if u&1 else 0) | (b<<9 if u&2 else 0))
def allowed(high,u):
    return rref(b for b in range(1,512)if not any(apply(A,apply(columns(b),apply(C,u))) for A,B,C in high))
@cache
def sub(s,n):
    if len(s)==n:return (s,)
    if n>len(s):return ()
    if n==0:return ((),)
    t=set()
    # RREF by columns with a specified leading coordinate in each row
    import itertools
    for piv in itertools.combinations(range(len(s)),n):
        opts=[[s[i]^a for a in span([s[j]for j in range(i)if j not in piv])]for i in piv]
        for g in product(*opts):t.add(g)
    return tuple(sorted(t))
def dual(x):
    r={}
    for i,a in enumerate(x):
        e=1<<i
        while a:
            j=a.bit_length()-1
            if j not in r:
                r[j]=(a,e);break
            v,t=r[j];a^=v;e^=t
        if not a:return None
    assert len(r)==18
    y=[0]*18
    for j in range(18):
        v,e=r[j]
        for k in bits(v^(1<<j)):e^=r[k][1]
        r[j]=1<<j,e
        for i in bits(e):y[i]|=1<<j
    return y
def simple(y):
    # Test simplicity by the J index. Coordinates inside each word are i,k,j.
    a=0
    for i in (0,9):
        for k in range(3):
            b=y>>(i+3*k)&7
            if b and a and a!=b:return False
            a|=b
    return True
def run(h,visit):
    us=[1,2,3];ts=[allowed(h,u) for u in us];m=[len(s)for s in ts]
    high=[xx(u,sum(v<<(3*i)for i,v in enumerate(b))) for a,b,c in h for u in (1,2)]
    stat=Counter()
    for ns in product(*(range(t+1)for t in m)):
        if sum(ns)!=14:continue
        for ss in product(*(sub(s,n) for s,n in zip(ts,ns))):
            stat['subspaces']+=1
            y=dual(high+[xx(u,b) for u,s in zip(us,ss)for b in s])
            if y is None:continue
            stat['bases']+=1
            for sh,(A,B,C)in zip((0,2),h):
                for r in range(2):
                    assert y[sh+r]==sum((1<<(9*i+3*k+j))for i in range(2)for k in bits(C[i])for j in range(3)if (A[j]>>r)&1)
            i=4
            for n in ns:
                g=y[i:i+n]
                if len(basis(a for a in span(g)[1:]if simple(a)))<n:break
                i+=n
            else:
                stat['hits']+=1
                visit(ss,y)
    return m,dict(stat)

def pack(y):
    v=0;p=0
    for j in range(6):
        a=y>>(3*j)&7
        if a:
            if v and v!=a:return (0,0)
            v=a;p|=1<<j
    return v,p
def masks(s,y,cap=2):
    # Choose the simple parts of the low dual space; at most two
    # projected first labels are available at each (u,v).
    n=len(s)
    by=defaultdict(list)
    for mask,t in enumerate(span(y)):
        v,_=pack(t)
        if v:by[v].append(mask)
    ys=sorted(by)
    def build(i,acc,k,groups):
        if i==len(ys):
            if k!=n:return
            # Direct-sum dual groups determine subspaces in S.
            ans=[]
            for v,t in groups:
                omit=[p for w,g in groups if w!=v for p in g]
                q=rref(a for r,a in enumerate(span(s)) if not any(dot(r,g)for g in omit))
                assert len(q)==len(t);ans.append((v,q))
            yield tuple(ans)
            return
        v=ys[i]
        b=rref(by[v])
        for a in range(min(cap,n-k,len(b)),-1,-1):
            for g in sub(b,a):
                if len(basis(acc+g))==k+a:
                    yield from build(i+1,acc+g,k+a,groups+([(v,g)]if a else []))
    return tuple(build(0,(),0,[]))
def ds(h,ss,y,cap=2):
    parts=[];j=4
    for u,s in enumerate(ss,1):
        p=masks(s,y[j:j+len(s)],cap)
        if not p:return
        parts.append(p);j+=len(s)
    for a in product(*parts):
        d=defaultdict(list)
        for u,g in enumerate(a,1):
            for v,ts in g:
                d[v].extend(xx(u,b)for b in ts)
        yield tuple((v,rref(s))for v,s in sorted(d.items()))
def generate(details=None,cap=2):
    total=Counter();cases=[];hist=Counter()
    for d,e in product(range(2),repeat=2):
        for z,w in permutations((1,2,3),2):
            h=list(setup(d,e,z,w))
            seen=set()
            def visit(ss,y):
                for k in ds(h,ss,y,cap):
                    total['decompositions']+=1;seen.add(k)
            m,stat=run(h,visit);total.update(stat)
            total['spans']+=len(seen)
            if seen:print(d,e,z,w,stat,len(seen),flush=True)
            for t in sorted(seen):
                poss=[]
                for v,s in t:
                    groups=[rref(p&511 or p>>9 for p in span(s)if p and p==xx(u,p&511 or p>>9))for u in (1,2,3)]
                    poss.append((len(s),sum(bool(g)for g in groups),tuple(map(len,groups))))
                hist[sum(2*g[1]for g in poss)]+=1
                cases.append((d,e,z,w,t))
    print(total,hist,flush=True)
    if details is not None:
        details['census']=dict(total)
        details['label_capacity']={str(k):v for k,v in hist.items()}
    return cases
if __name__=='__main__':
    import json
    Path('splitsets.json').write_text(json.dumps(generate()),encoding='ascii')

