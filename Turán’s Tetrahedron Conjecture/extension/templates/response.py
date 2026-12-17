"""Exhaustive test of the one- and two-colour replacement graphs."""
from itertools import combinations,combinations_with_replacement as reps,product

def audit(n):
    P=range(n)
    terms=[t for t in reps(P,3) if t[0]!=t[-1]]
    key={t:1<<j for j,t in enumerate(terms)}
    def mask(*t):return key.get(tuple(sorted(t)),0)
    quads=[]
    for v in reps(P,4):
        b=set(mask(*t) for t in combinations(v,3))
        if 0 not in b:quads.append(sum(b))
    def free(h):return all((h&q)!=q for q in quads)
    base=h1=h2=0
    # enumerate possible completions on a fixed pair 0,1
    store={}
    for m in range(1<<len(terms)):
        if not free(m):continue
        base+=1
        def t(*q):return int(bool(m&mask(*q)))
        for pair in [0,1]:
            # 00k or 01k; k=0 contributes nothing in the first case
            bit=[mask(0,pair,k) for k in P]
            b=m&~sum(bit)
            if b in store.get(pair,set()):continue
            store.setdefault(pair,set()).add(b)
            w=[2*k+3 for k in P]
            if pair:
                H={(i,j): (i==0 and j==1) or (i<2 and j>=2 and t(i,i,j)) or
                  (i>=2 and t(0,i,j) and t(1,i,j)) for i,j in reps(P,2)}
            else:H={(i,j): i==0 or t(0,i,j) for i,j in reps(P,2)}
            def cost(y):
                return sum(w[i]*w[j]*w[k] for i,j,k in product(P,repeat=3) if y&mask(i,j,k))
            f=cost(b)
            for s in range(1<<n):
                if not pair and s&1:continue
                S=[k for k in P if s>>k&1]
                u=b+sum(bit[k] for k in S)
                independent=not any(H[z] for z in reps(S,2))
                assert independent==free(u)
                if not independent:continue
                if pair:
                    h2+=1
                    val=3*w[0]*w[1]*sum(w[k]*(1+(k>=2)) for k in S)
                else:
                    h1+=1
                    val=3*w[0]**2*sum(w[k] for k in S)
                assert cost(u)-f==val
    assert h1==h2==base
    print('order',n,'admissible',base,'extensions',h1,h2,'bases',*(len(store[k]) for k in [0,1]))
if __name__=='__main__':
    for n in [2,3,4]:audit(n)
