from splitline import *
from itertools import combinations
@cache
def options(t,s,e,y):
    return tuple((p,d) for p,f,w,d in reducegroup(s,2) if e==f and y==w)
def alive(cases=None):
    for i,(d,e,z,w,l) in enumerate(lists(cases)):
        for t in range(1,8):
            a=[choices(t,v,s,1)for v,s in l]
            for pick in product(*a):
                k=sum(len(p)for p,q in pick)
                if 2<=k<=3:
                    st=[x for p,q in pick for x in p]
                    if len(basis(st))!=k:continue
                    h=len(basis(x for p,q in pick for x in q))
                    if h<k+2:continue
                    assert h==k+2
                    yield i,t,k,l,pick,list(setup(d,e,z,w))
def gg(q):return q&511 or q>>9
def oblong(b,c):
    return sum(b<<(9*j) for j in bits(c))
def mod(b,t):
    k=1<<(t.bit_length()-1)
    return sum((x^t if x&k else x)<<(3*j) for j,x in enumerate(columns(b)))
def force(l,h):
    ht=[xx(u,sum(v<<(3*i)for i,v in enumerate(b))) for a,b,c in h for u in (1,2)]
    y=dual(ht+[p for v,s in l for p in s])
    assert y is not None
    j=4;group=[]
    for v,s in l:
        z=[]
        for g in y[j:j+len(s)]:
            r,b=pack(g);assert r==v
            z.append(b)
        group.append(tuple(z));j+=len(s)
    return group
def value(pts,s,c,t):
    g=[xx(u,b)for u,b,l in pts]
    r=span(g)
    a=[0]*len(pts)
    for q,z in zip(s,c):
        for j in bits(r.index(q)):a[j]^=z
    return xor_sum(oblong(mod(b,t),y)for (u,b,l),y in zip(pts,a)if l)
def highvalue(h,t):
    return tuple(oblong(mod(sum(v<<(3*i)for i,v in enumerate(b)),t),c[0]|c[1]<<3)for a,b,c in h)
def survey():
    stat=Counter()
    for i,t,k,l,p,h in alive():
        o=[options(t,s,e,y)for (v,s),(e,y)in zip(l,p)]
        c=force(l,h);hi=highvalue(h,t)
        assert all(o)
        m={0:1}
        for u in hi:
            q=Counter(m)
            for a,n in m.items():q[a^u]+=n
            m=q
        for (v,s),opts,cs in zip(l,o,c):
            vs=Counter(value(q,s,cs,t)for q,d in opts)
            nm=Counter()
            for a,n in m.items():
                for u,b in vs.items():nm[a^u]+=b*n
            m=nm
        print(i,t,k,[len(x) for x in o],len(m),sum(m.values()),m[0],flush=True)
        stat[k,'potential']+=sum(m.values());stat[k,'feasible']+=m[0]
    print(stat,flush=True)
if __name__=='__main__':survey()

