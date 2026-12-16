"""Check viable anchor patterns for links on ordered layers."""
from chains import *
def embedding(positive,last,pos,new):
    # Parameters are actually bits (zero denotes forward orientation).
    sig=[0,positive,last];sig.insert(pos,new)
    def f(i,k):
        return ((i>0)-k)%3 if positive else k
    def vertex(i,k):
        slot=pos if i==3 else i+(i>=pos)
        if i<3:k=f(i,k)
        return slot*6+sig[slot]*3+k
    out=tuple(tuple(sum(int(edge(vertex(i,a),vertex(j,b),vertex(3,h)))<<(3*a+b) for a,b in product(V,V)) for i,j in combinations(V,2)) for h in V)
    ords=[0,1,2];ords.insert(pos,3)
    return out,ords,sig
@cache
def maxima(x,y,z):
    out=[]
    s=singlescore(x,y,z)
    for a,b,c in product(range(8),repeat=3):
        if pop(a)+pop(b)+pop(c)!=s:continue
        if adj(x,a)&b or adj(y,a)&c or adj(z,b)&c:continue
        out.append((a,b,c))
    return out
def mapsforward(sign,j):
    return tuple((k if not sign else ((j>0)-k)%3) for k in V)
def choose4(st,loss=0):
    for u,v,p,h in product(range(2),range(2),range(4),range(2)):
        extra,order,sigs=embedding(u,v,p,h)
        sig={k:s for k,s in zip(order,sigs)}
        tags=tuple(tuple(x&y for x,y in zip(st,M)) for M in extra)
        optlevel=sum(singlescore(*z) for z in tags)
        if optlevel<=15-loss:continue
        def almost(x,y,z):
            q=singlescore(x,y,z)-(optlevel-16+loss)
            return [(a,b,c) for a,b,c in product(range(8),repeat=3) if pop(a)+pop(b)+pop(c)>=q and not (adj(x,a)&b or adj(y,a)&c or adj(z,b)&c)]
        fn=almost if loss else maxima
        for opt in product(*(fn(*t) for t in tags)):
            to=[sum(((opt[z][a]>>i)&1)<<(3*i+z) for i,z in product(V,V)) for a in V]
            if max(map(pop,to))>6:continue
            m={(i,j):x for (i,j),x in zip(combinations(V,2),st)}
            for i,q in enumerate(to):m[i,3]=q
            ids={j:mapsforward(u,j) if j!=3 else tuple(V) for j in order}
            def raw(i,j):
                x=m[i,j] if i<j else trans(m[j,i])
                return reindex(x,ids[i],ids[j])
            groups={}
            for t in combinations(order,3):
                flip=sig[t[0]]
                def M(j):
                    return tuple((3-x)%3 if flip else x for x in mapsforward(flip^sig[t[1]],j))
                codes=tuple(reindex(raw(t[a],t[b]),M(a),M(b)) for a,b in combinations(V,2))
                x,y,z=codes
                assert z&product_forbid(x,y,masks(12,18))==0
                if 3 not in t:assert codes==st
                groups[t]=codes
            yield order,tuple(sigs),groups,to
def solve():
    D=heavy()
    count=Counter()
    for st in D:
        out=Counter()
        for order,sig,sub,to in choose4(st):
            count['total']+=1
            if any(min(map(pop,c))>=6 for c in sub.values()):continue
            count['no666']+=1
            new=[c for t,c in sub.items() if 3 in t and sum(map(pop,c))>=17]
            assert new
            if any(c not in D for c in new):continue
            count['alive']+=1
            out[tuple(map(pop,to)),tuple(new)]+=1
        if out:print(st,len(out),list(out.items())[:4])
    print(count)
if __name__=='__main__':solve()
