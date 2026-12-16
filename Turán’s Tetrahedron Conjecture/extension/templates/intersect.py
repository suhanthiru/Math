"""Intersect two maximum link templates. All weights normalized by
class mass 1. The two signed scalar balances leave at most 3 layers."""
from line import *
def laws(n):
    # Full rank on columns (1,tag1,tag2), strictly positive null balance.
    for w in product(product((-1,0,1),repeat=2),repeat=n):
        if n==1:
            if w[0]!=(0,0):continue
            y=(1,)
        elif n==2:
            if w[0]==(0,0) or any(a+b for a,b in zip(*w)):continue
            y=(1,1)
        else:
            def det(x,z):return x[0]*z[1]-x[1]*z[0]
            y=tuple(det(w[(i+1)%3],w[(i+2)%3]) for i in V)
            if max(y)<0:y=tuple(-v for v in y)
            if min(y)<=0:continue
        u,v=zip(*w)
        assert sum(a*b for a,b in zip(u,y))==sum(a*b for a,b in zip(v,y))==0
        if u<=v:yield u,v,y
@cache
def candidates(s,u):
    n=len(u);pairs=tuple(combinations(range(n),2))
    C=[]
    for a in product(*[[m for m in layers(s>>j&1) if tag(m)==u[j]] for j in range(n)]):
        for edges in compatible(s,a,lambda i,j:5-u[i]*u[j]):
            G=dict(zip(pairs,edges))
            D=tuple(sum(link(a,i,j,G)<<j for j in range(3*n)) for i in range(3*n))
            C.append((a,edges,D))
    return C
def independent(A,B,w):
    m=[a&b for a,b in zip(A,B)]
    common=sum((x>>i&1)<<i for i,x in enumerate(m))
    weight=sum(w[i//3] for i in range(len(m)) if common>>i&1)
    rest=((1<<len(m))-1)^common
    def visit(z):
        if not z:return (0,0)
        k=(z&-z).bit_length()-1
        t=z^(1<<k)
        a,b=visit(t&~m[k])
        return max((a+w[k//3],b|(1<<k)),visit(t)) if t&m[k] else (a+w[k//3],b|(1<<k))
    score,ids=visit(rest)
    return weight+score,ids,common
def check():
    for n in (1,2,3):
        count=bad=tight=0
        for s in range(1<<n):
            for u,v,w in laws(n):
                for A,B in product(candidates(s,u),candidates(s,v)):
                    total,N,W=independent(A[2],B[2],w)
                    count+=1
                    if total>2*sum(w):
                        bad+=1
                        if bad<=5:log('failure',n,s,w,A[:2],B[:2],total,N,W)
                    tight+=total==2*sum(w)
        log(n,'trials',count,'tight',tight,'bad',bad)
if __name__=='__main__':check()
