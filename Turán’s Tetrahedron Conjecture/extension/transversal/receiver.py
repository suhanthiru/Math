"""Integer audit of the receiving-set estimates for arbitrary pair covers."""
from itertools import combinations as c, combinations_with_replacement as cr, product
from random import Random

rnd = Random(391305)
def key(*x): return tuple(sorted(x))

def maximal(t,sets):
    return not any(all(key(*(z[:i]+z[i+1:])) in t for i in range(4)) for z in sets)

def audit(w,S,g,h,cache):
    n=len(w); N=sum(w); B=set(range(n))-S
    a=sum(w[x] for x in S); b=N-a
    H=lambda i,j,k:int(key(i,j,k) in h)
    G=lambda i,j:int(key(i,j) in g)
    def M(u,v,y):
        return sum(w[i]*w[j]*w[k]*H(i,j,k) for i,j,k in product(u,v,y))
    A=M(S,S,S); D=M(S,S,B); J=M(S,B,B); Q=M(B,B,B)
    V=W=E=F=U=T=L=X=0
    d={j:sum(w[k]*G(j,k) for k in B) for j in B}
    m={j:a*a-M(S,S,[j])//w[j] for j in B}
    for i in S:
        f=sum(w[k]*G(i,k) for k in B)
        F+=w[i]*f;U+=w[i]*f*f
    for j in B:
        V+=w[j]*d[j]**2
        W+=w[j]*m[j]; E+=w[j]*d[j]
        for k in B:
            x=sum(w[i]*H(i,j,k) for i in S)
            assert x*x<=m[j]+m[k]
            if not G(j,k): continue
            r,s=sorted([d[j],d[k]])
            assert r>0 and 2*r*s*x+r*r*s <= r*s*(r+s)+d[k]*m[j]+d[j]*m[k]
            X+=w[j]*w[k]*x
            L+=w[j]*w[k]*r
            T+=w[j]*w[k]*sum(w[u]*G(j,u)*G(k,u) for u in B)
    assert D+W==a*a*b and J<=X+2*b*F-U
    assert Q<=3*b*E-3*V+T and T<=L
    assert 2*X+L<=2*(V+W)
    e=sum(w[i]*w[j]*G(i,j) for i,j in product(range(n),repeat=2))
    assert e==a*a+E+2*F
    # Strongest possible reverse bound, using arbitrary pair deletions
    # to cover the H-triples on S, disregarding interactions outside S.
    Y=frozenset(q for q in h if set(q)<=S)
    if Y and len(S)<=4:
        k=(tuple(w),frozenset(S),Y)
        if k not in cache:
            pairs=list(cr(sorted(S),2))
            missing=min(sum((1+(i!=j))*w[i]*w[j] for i,j in pairs if (i,j) in Z)
              for mask in range(1<<len(pairs))
              for Z in [{p for j,p in enumerate(pairs) if mask>>j&1}]
              if all(any(ab in Z for ab in c(q,2)) for q in Y))
            cache[k]=missing
        ct=cache[k]
        assert 3*a*ct>A
        R3=3*a*(e-ct)
    else:
        R3=3*a*e-A-int(A>0)
    mtotal=A+3*D+3*J+Q
    assert mtotal==M(range(n),range(n),range(n))
    gap6=6*N*e-2*mtotal-2*R3
    assert gap6>=6*U+L
    if gap6==0:
        assert not (E or F or A or W) and not (Q or J)
    return int(gap6==0)

def cases(n,tries):
    I=range(n); pairs=list(cr(I,2))
    triples=[p for p in cr(I,3) if p[0]!=p[-1]]
    quads=list(cr(I,4)); count=eq=0; cache={}
    for i in range(tries or (1<<len(pairs))):
        g={p for j,p in enumerate(pairs) if ((i>>j)&1 if not tries else rnd.randrange(2))}
        S={k for k in I if rnd.randrange(2)} if tries else set()
        g.update(cr(sorted(S),2))
        good=[p for p in triples if any(ab in g for ab in c(p,2))]
        for m in range(1 if tries else 1<<len(good)):
            if tries:
                h=set(); rnd.shuffle(good)
                for p in good:
                    if rnd.randrange(5) and maximal(h|{p},quads): h.add(p)
            else:
                h={p for j,p in enumerate(good) if m>>j&1}
                if not maximal(h,quads): continue
            for u in range(1 if tries else 1<<n):
                if not tries:
                    S={k for k in I if u>>k&1}
                    if not set(cr(sorted(S),2))<=g: continue
                for w in ([[rnd.randrange(1,15) for _ in I]] if tries else [[1]*n,list(range(1,n+1))]):
                    count+=1; eq+=audit(w,S,g,h,cache)
    print("colours",n,"checks",count,"tight",eq,"nontrivial internal subproblems",len(cache))
    return count
if __name__=="__main__":
    print("total",cases(3,0)+sum(cases(n,500) for n in range(4,8)))
