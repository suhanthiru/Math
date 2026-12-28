"""Second exact contraction of the ratio certificates.

Here the inverse permutations are applied by acting on ket column
indices, the embedding vectors are sparse sums, and both triangles of
the Gram multipliers are used. Equivalent moments are identified by
enumerating the full two-sided permutation orbit of a new representative.
"""
from itertools import permutations,product,combinations_with_replacement
from math import prod
from fractions import Fraction
from functools import cache
from pathlib import Path
import numpy as np
from flint import fmpz_mat
import time

p3=list(permutations(range(3)))
pst=list(product(range(6),repeat=4))
psort=list(combinations_with_replacement(range(6),4))
sindex={s:i for i,s in enumerate(psort)}
sorted_id=[sindex[tuple(sorted(w))] for w in pst]
letters=list(product(range(4),repeat=3))


def weight(u):
    return sum(x>=2 for x in u),sum(x in (1,3) for x in u)


def swap(u):
    return tuple((i+2)%4 for i in u)


def ids():
    eq={}
    links=[]
    num=0
    inv=[p3.index(tuple(p.index(i) for i in range(3))) for p in p3]
    maps={}
    for f,g in product(p3,repeat=2):
        q=[p3.index(tuple(g.index(p[f[i]]) for i in range(3))) for p in p3]
        maps[f,g]=q
    for u,v in product(letters,repeat=2):
        if weight(u)!=weight(v):continue
        for p in psort:
            if (u,v,p) not in eq:
                num+=1
                for (f,g),M in maps.items():
                    w=tuple(sorted(M[i] for i in p))
                    r=tuple(sorted(inv[i] for i in w))
                    a=tuple(u[i] for i in f)
                    b=tuple(v[i] for i in g)
                    for l,h in ((a,b),(swap(a),swap(b))):
                        eq[l,h,w]=num;eq[h,l,r]=num
            for slot in range(3):
                t=p3[p[0]][slot]
                if not all(p3[x][slot]==t for x in p):continue
                if (u[slot]//2)!=(v[t]//2):continue
                if u[slot]!=v[t]:links.append(((u,v,p),None))
                else:
                    a=list(u);b=list(v);a[slot]=b[t]=0
                    links.append(((u,v,p),(tuple(a),tuple(b),p)))
    assert len(eq)==50400 and num==510
    reps=list(range(num+1))
    def rep(i):
        while reps[i]!=i:i=reps[i]
        return i
    for a,b in links:
        k,l=rep(eq[a]),rep(eq[b] if b else 0)
        reps[max(k,l)]=min(k,l)
    R={w:rep(i) for w,i in eq.items()}
    assert len(set(R.values()))==427
    return R


@cache
def local(c):
    v=list(product(range(3),repeat=3))
    def e(*a):
        z=np.zeros(27,dtype=np.int64)
        z[v.index(a)]=1
        return z
    if not c:
        alt=sum((1 if p in [(0,1,2),(1,2,0),(2,0,1)] else -1)*e(*p) for p in p3)
        x,y,z=e(1,0,0),e(0,1,0),e(0,0,1)
        T=[[e(0,0,0)],[alt],[x-y,x+y-2*z]]
    else:
        x=sum(e(i,0,i) for i in range(3))
        y=sum(e(0,i,i) for i in range(3))
        T=[[e(0,0,1)],[e(0,1,2)-e(1,0,2)],[x+y,x-y]]
    A=np.zeros((6,27,27),dtype=np.int64)
    for j,p in enumerate(p3):
        for i,a in enumerate(v):
            row=v.index(tuple(a[t] for t in p))
            A[j,row,i]=1
    G=A.reshape(6,-1)@A.reshape(6,-1).T
    W=np.empty_like(G)
    for i in range(6):
        for j in range(6):
            W[i,j]=[2,-3,7][[3,9,27].index(G[i,j])]
    # The coefficient matrix uses integer multiples of the inverse.
    assert (W@G==120*np.eye(6,dtype=int)).all()
    if c:
        A=A.reshape(6,9,3,9,3).transpose(0,1,4,3,2).reshape(6,27,27)
    return [np.array([[W@(b@A@d) for d in t] for b in t]) for t in T]


@cache
def full(c,p):
    # Collect words only after forming their full tensor coefficient.
    mats=[local(c)[i] for i in p]
    assert 24*prod(int(np.max(abs(x))) for x in mats)<2**60
    M=mats[0]
    for A in mats[1:]:
        M=np.einsum('ijp,abq->iajbpq',M,A).reshape(len(M)*len(A),len(M)*len(A),-1)
    C=np.zeros((126,len(M)**2),dtype=np.int64)
    for i,j in enumerate(sorted_id):
        C[j]+=M[:,:,i].ravel()
    return len(M),fmpz_mat(C.tolist())


def run(file,r,R):
    with np.load(file,allow_pickle=False) as data:
        scale=1<<(2*int(data['bits']))
        W=[0]*511
        A=[0]*511
        h=0
        for label in data.files:
            if label=='bits':continue
            if label=='B2':continue
            c=int(label[1]);row=int(label[2]);t=tuple(map(int,label[3:]))
            L={}
            for w in letters:
                i,j=weight(w[:3-c]);k,l=weight(w[3-c:])
                if list(w[:3-c])!=sorted(w[:3-c]) or i-k>1-c:continue
                L.setdefault((i-k,j-l),[]).append(w)
            rows=list(L.values())[row]
            n,M=full(c,t)
            B=data[label]
            assert len(B)==len(rows)*n
            V=[fmpz_mat(z.tolist()) for z in np.split(B,len(rows))]
            for i,u in enumerate(rows):
                for j,v in enumerate(rows):
                    q=u[:3-c]+v[3-c:];p=v[:3-c]+u[3-c:]
                    H=V[i]*V[j].transpose()
                    F=M*fmpz_mat(n*n,1,H.entries())
                    for x,y in zip(psort,F.entries()):
                        W[R[q,p,x]]+=int(y)
            h+=1
        assert h==216
        for nm in ['goal','B2']:
            if nm!='goal' and nm not in data.files:continue
            if nm=='goal':
                B=fmpz_mat([[r.denominator],[r.numerator]])
                s,d,m=1,2,Fraction(1,r.denominator**2)
            else:
                B=fmpz_mat(data['B2'].tolist())
                s,d,m=4979,10000,Fraction(-1,scale)
            H=B*B.transpose()
            for i,j,w in product(range(2),range(2),product((0,1),repeat=4)):
                k=R[(0,i,2+j),(0,j,2+i),tuple(sorted(w))]
                A[k]+=int(H[i,j])*m*Fraction(-s,d)**sum(w)
    t=R[(2,1,3),(2,1,3),(0,0,0,0)]
    assert t==R[(0,0,0),(0,0,0),(0,0,0,0)]
    y=[a-Fraction(b,scale*120**4) for a,b in zip(A,W)]
    return y[t]-sum(abs(q) for i,q in enumerate(y) if i not in (t,0))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    base=Path(__file__).resolve().parent
    since=time.perf_counter()
    labels=ids()
    exact=[Fraction(line.split()[1]) for line in (base/'cover_ratio.log').read_text(encoding='utf-8-sig').splitlines() if line.startswith('exact ')]
    assert len(exact)==4
    for a,r,L in zip('abcd',('1/3','187/500','2/5','87/200'),exact):
        lower=run(base/('ratio-'+a+'.npz'),Fraction(r),labels)
        assert lower==L
        print('verified',r,lower,'seconds',round(time.perf_counter()-since,3),flush=True)
