"""Independent, noncanonical audit on all 3^10 orientations.

Requires the three small-all-*.json files in the current directory. Python 3,
no solver, network or other project code. Uses the signed difference of the
two inequality multipliers, checks each one is strictly positive and checks
the maximum over EVERY admissible subset on the five slots using this sign.
"""
import hashlib,json
from fractions import Fraction
from pathlib import Path
from itertools import product,combinations,permutations
if not __debug__: raise RuntimeError('Run with assertions enabled')
T=18*10**18
def tables(name):
    f=Path('small-all-'+name+'.json')
    obj=json.loads(f.read_bytes())
    print(name,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
    assert obj['mode']=='all' and obj['objective']==name
    assert obj['factor_scale']==10**9 and obj['weight_scale']==10**11
    W={}
    for key,(p,q) in obj['weights'].items():
        assert type(p)==type(q)==int and p>q>=0
        W[int(key)]=(p-q)*2*10**7
    A=[0]*(27*27);B=[0]*(27**3)
    for k,r,states,rows in obj['blocks']:
        assert k in (1,3) and len(states)==len(rows)
        assert len(set(map(len,rows)))==1
        assert all(type(x) is int for row in rows for x in row)
        for c,x in zip(states,rows):
            for d,y in zip(states,rows):
                z=18*sum(a*b for a,b in zip(x,y))
                if k==3:B[r*729+27*c+d]+=z
                else:
                    assert r==0
                    A[c*27+d]+=z
    base=[0]*27
    for t in range(27):
        ab,ac,bc=t%3,t//3%3,t//9
        s=int(not ab)
        Q=int(not ab and not ac and bc!=0)
        V9=(3*(ab==1)-1)*(3*(ac==1)-1)
        base[t]=[T*s,T*Q,(T//18)*(9*s-3+42*V9+396*Q)][NAMES.index(name)]
    return W,A,B,base

NAMES=['r','x0,0,1','x0.5,21,22']
limits=[Fraction(8065550235336574687,22500000000000000000),Fraction(14695895300737,70312500000000000),Fraction(10083752219517631,562500000000000000)]
def main():
    certs=[tables(name) for name in NAMES]
    n=5;P=range(n)
    slots=list(combinations(P,3))
    quartets=[sum(1<<slots.index(i) for i in combinations(f,3)) for f in combinations(P,4)]
    # Code for root+two unlabelled private vertices
    red=[min(i+3*j+9*k,j+3*i+9*((-k)%3)) for k in range(3) for j in range(3) for i in range(3)]
    # The links appearing in the degree multiplier are the positions a,d,e.
    allrows=[(a,b,c,d,e,slots.index(tuple(sorted([a,d,e])))) for a,b,c,d,e in permutations(P)]
    peaks=[None]*3
    visits=0
    for digits in product(range(3),repeat=10):
        # Each entry at ij is zero for missing, 1 for i->j and 2 for j->i.
        X=[[0]*n for _ in P]
        for (i,j),d in zip(combinations(P,2),digits):X[i][j]=d;X[j][i]=(-d)%3
        allowed=0
        for k,R in enumerate(slots):
            if all(sum(X[i][j]==1 for j in R)<=1 and sum(X[i][j] for j in R)>0 for i in R):
                allowed+=1<<k
        # Positive degree multipliers imply best score at an inclusion-maximal subset.
        # Remove one arbitrary edge from the first still unhit tetrahedron.
        todo=[allowed];good=set()
        while todo:
            edges=todo.pop()
            H=next((q for q in quartets if (q&edges)==q),None)
            if H is None:good.add(edges);continue
            while H:
                bit=H&-H;todo.append(edges^bit);H-=bit
        visits+=len(good)
        scores=[0,0,0]
        coeff=[[0]*10 for _ in certs]
        for a,b,c,d,e,idx in allrows:
            t=X[a][b]+3*X[a][c]+9*X[b][c]
            l=red[t]
            r=red[X[a][d]+3*X[a][e]+9*X[d][e]]
            m=27*l+r
            p=t*729+27*(X[a][d]+3*X[b][d]+9*X[c][d])+X[a][e]+3*X[b][e]+9*X[c][e]
            for u,(W,A,B,L) in enumerate(certs):
                v=W[l]
                scores[u]+=L[t]+A[m]+B[p]-5*v
                coeff[u][idx]+=9*v
        for u,delta in enumerate(coeff):
            top=scores[u]+max(sum(k for i,k in enumerate(delta) if edges>>i&1) for edges in good)
            if peaks[u] is None or peaks[u]<top:peaks[u]=top
    print('labelled orientations',3**10,'tested completions',visits)
    for n,peak,expected in zip(NAMES,peaks,limits):
        result=Fraction(peak,120*T)
        print(n,result,'match',expected==result)
        assert result==expected
if __name__=='__main__': main()
