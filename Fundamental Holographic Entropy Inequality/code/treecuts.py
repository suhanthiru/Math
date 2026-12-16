"""Exact graph inequalities from terminal medians.
Each expression is a ternary majority tree. Join two expression roots by
one edge. Every majority node is attached by unit edges to its three children.
"""
from stars import *
from closure import closure,dec
from lift import lv
from functools import lru_cache
@lru_cache(maxsize=30000)
def evaltree(n,f):
    if type(f)==int:
        return M(n)[:,f],np.zeros(2**n-1,dtype=np.int16)
    L=[evaltree(n,g) for g in f]
    mid=(sum(x for x,s in L)>=2).astype(np.int16)
    e=sum(s+(mid^x) for x,s in L)
    return mid,e
def cut(n,t):
    (x,a),(y,b)=[evaltree(n,f) for f in t]
    return (x^y)+a+b
def graph(n,t):
    V=n+1
    E=[]
    def rec(f):
        nonlocal V
        if type(f)==int:return f
        v=V;V+=1
        for g in f:E.append([v,rec(g),1])
        return v
    E.append([rec(t[0]),rec(t[1]),1])
    return {'vertices':V,'edges':E}
def witness(v,result):
    test,z=result
    assert test is False
    i,j,gap,P,parents=z
    def T(k):
        return k if parents[k] is None else tuple(T(z) for z in parents[k])
    t=T(i),T(j)
    e=cut(len(v).bit_length(),t)
    assert e@np.asarray(v)==gap
    return t,e

def oldtree(v):
    rc,(size,P,parents)=closure(v,5000)
    assert rc
    F=[]
    for i,prev in enumerate(parents):
        F.append(i if prev is None else tuple(F[z] for z in prev))
    return F,P
def basic_lift(n):
    # old purifier n-1 at old level becomes n at the next level
    rename=lambda f:tuple(rename(g) for g in f) if type(f)==tuple else (n if f==n-1 else f)
    F,P=oldtree(hipvec('F7'))
    assert n==8
    G=[rename(f) for f in F]
    # any terminal or median of two old terminals with H
    A=[n-1]+[(n-1,i,j) for i,j in it.combinations(list(range(n-1))+[n],2)]
    rows=[]
    for i,x in enumerate(A):
        for y in G+A[:i]:
            rows.append(cut(n,(x,y)))
    return np.stack(rows)
def addtree(v,omit_limit=6000,badmax=120):
    """Generate many violated linear tests at once, including ones not needed
    to find a single witness. Tight intermediates with no prior error only."""
    n,L,R=terms(v)
    from closure import enc,pins
    P=[(enc(x,L),enc(y,R)) for x,y in zip(pins(n,L),pins(n,R))]
    F=list(range(n+1))
    idx={(x,y):i for i,(x,y) in enumerate(P)}
    A=[]
    rows=[]
    i=0
    def med(a,b,c):return (a&b)|(b&c)|(a&c)
    while i<len(P):
        x,y=P[i]
        mask=0
        for j in range(i):
            a,b=P[j]
            slack=(x^a).bit_count()-(y^b).bit_count()
            if slack<0:
                e=cut(n,(F[i],F[j]))
                assert int(np.asarray(v)@e)==slack
                rows.append(e)
                if len(rows)>=badmax:return np.stack(rows)
            if not slack:
                mask|=1<<j
                if len(P)>=omit_limit or rows and len(P)>600:continue
                common=mask&A[j]
                while common:
                    k=(common&-common).bit_length()-1;common&=common-1
                    c,d=P[k];p=(med(x,a,c),med(y,b,d))
                    if p not in idx:
                        idx[p]=len(P)
                        P.append(p)
                        F.append((F[i],F[j],F[k]))
        A.append(mask);i+=1
    return np.stack(rows) if rows else None
if __name__=='__main__':
    from liftlp import equalities
    t=time.monotonic()
    v,L,R,a,s,u,w,p,B=equalities()
    S=basic_lift(8)
    print(len(S),'sec',round(time.monotonic()-t,2),flush=True)
    np.save('tmp/basic.npy',S)
    for file in sys.argv[1:]:
        for i,c in enumerate(json.load(open(file))):
            q=lv(v,c[:20],c[20:])
            D=fastfilter(q,S)
            print(file,i,D.min(),(D<0).sum(),(D==0).sum(),flush=True)
