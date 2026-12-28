"""Second exact replay of the signed Euler and first crossing data."""
from audit_maps import *
from itertools import combinations_with_replacement


def direct_operators(R,l,r):
    H=[0]*511
    J=[[0]*511 for _ in [0,1]]
    w=list(l)
    # A surviving-slot swap sends ket b to bra a, whereas
    # the Werner swaps occur before these test permutations.
    for a in range(4):
        for v in combinations_with_replacement(range(4),2):
            for i in range(2):
                if weight((a,0,2+i))!=weight(v+(2,)):continue
                for n in range(5):
                    coef=w.pop(0)
                    seq=[0]*(4-n)+[2]*n
                    J[i][R[(a,i,2+i),v+(2+i,),tuple(seq)]]+=coef
                    for j in range(2):
                        ket=(a,j,2+i)
                        bra=v+(2+j,)
                        for bits in product((0,1),repeat=4):
                            # Write the destination of each ket slot directly.
                            ways=[]
                            for p,b in zip(seq,bits):
                                if p==0:new=(0,2,1) if b else (0,1,2)
                                else:new=(1,2,0) if b else (1,0,2)
                                ways.append(p3.index(new))
                            h=R[ket,bra,tuple(sorted(ways))]
                            H[h]+=coef*r**j*Fraction(-1,2)**sum(bits)
    assert len(l)==50 and not w
    return H,J[0],J[1]


def multipliers(data,R):
    W=[0]*511
    scale=1<<(2*int(data['bits']))
    h=[0,0]
    for label in data.files:
        if label in ['bits','B2','multipliers']:continue
        mapped=label[1]=='3'
        if mapped:
            c=1;slot=int(label[2])
            rows=families(c,slot)[int(label[3:])]
            assert slot in [0,2] and len(set(w[slot] for w in rows))<=2
            n,M,fac=16,new_matrix(slot),1
        else:
            c=int(label[1])
            rows=families(c,None)[int(label[2])]
            n,M=full(c,tuple(map(int,label[3:])))
            fac=10000**4
        B=data[label]
        assert B.dtype.kind=='i' and len(B)==len(rows)*n
        V=[fmpz_mat(z.tolist()) for z in np.split(B,len(rows))]
        for i,u in enumerate(rows):
            for j,v in enumerate(rows):
                q=u[:3-c]+v[3-c:];p=v[:3-c]+u[3-c:]
                H=V[i]*V[j].transpose()
                F=M*fmpz_mat(n*n,1,H.entries())
                for x,y in zip(psort,F.entries()):
                    W[R[q,p,x]]+=int(y)*fac
        h[mapped]+=1
    assert h==[216,32]
    B=fmpz_mat(data['B2'].tolist())
    H=B*B.transpose()
    M=[Fraction(q,scale*1200000**4) for q in W]
    for i,j,w in product(range(2),range(2),product((0,1),repeat=4)):
        k=R[(0,i,2+j),(0,j,2+i),tuple(sorted(w))]
        M[k]+=Fraction(int(H[i,j]),scale)*Fraction(-4979,10000)**sum(w)
    return M


def validate(base,alpha,r,mu,first,R):
    with np.load(base/('euler-'+alpha+'.npz'),allow_pickle=False) as z:
        multiplier=[Fraction(int(x),1<<(10+int(z['bits']))) for x in z['multipliers']]
        H,U,V=direct_operators(R,multiplier,r)
        D=multipliers(z,R)
    L=[x-y-mu*(a+r*b) for x,y,a,b in zip(H,D,U,V)]
    J=[b-r*a if first else a+r*b for a,b in zip(U,V)]
    t=R[(2,1,3),(2,1,3),(0,0,0,0)]
    def bound(P):
        return P[t]-sum(abs(q) for i,q in enumerate(P) if i not in (t,0))
    return bound(L),bound(J),multiplier


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    base=Path(__file__).resolve().parent
    R=ids()
    expected=[list(map(Fraction,s.split()[1:])) for s in (base/'cover_euler.log').read_text(encoding='utf-8-sig').splitlines() if s.startswith('exact ')]
    assert len(expected)==4
    for names,right,margin,first in [('ab','473/1000','3/100000',True),('cd','547/1000','3/100000',False)]:
        last=None
        for a,r in zip(names,('233/500',right)):
            x,y,w=validate(base,a,Fraction(r),Fraction(margin),first,R)
            assert [x,y]==expected.pop(0) and min(x,y)>0
            if last is not None:assert last==w
            last=w
            print('verified',a,r,x,y,flush=True)
