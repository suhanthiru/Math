"""Alternative conditional test contraction including both triangles."""
from audit_ratio import *
from itertools import combinations


@cache
def new_matrix(slot):
    # First act on an input ket. Transpose the final slot and apply
    # the reduction on its individual matrix units (no partial traces).
    T=list(product(range(3),repeat=3))
    e=np.zeros((6,27,27),dtype=int)
    H=np.zeros_like(e)
    for j,p in enumerate(p3):
        for i,u in enumerate(T):
            v=tuple(u[r] for r in p)
            e[j,T.index(v),i]=1
            l=v[:2]+u[-1:];r=u[:2]+v[-1:]
            H[j,T.index(l),T.index(r)]-=4979
            if l[slot]==r[slot]:
                for a in range(3):
                    q=l[:slot]+(a,)+l[slot+1:]
                    b=r[:slot]+(a,)+r[slot+1:]
                    H[j,T.index(q),T.index(b)]+=10000
    G=e.reshape(6,-1)@e.reshape(6,-1).T
    W=np.choose(np.searchsorted([3,9,27],G),[2,-3,7])
    assert np.array_equal(W@G,120*np.eye(6,dtype=int))
    a=np.array([[int(i==k and j==0)+c*int(j==k and i==0) for i,j,k in T] for c in [1,-1]])
    Y=(W@(a@H@a.T).reshape(6,-1)).reshape(6,2,2).astype(object)
    # Form each tensor product with two independent pairs of sites.
    Z={(i,j):np.kron(Y[i],Y[j]) for i,j in product(range(6),repeat=2)}
    M=np.zeros((126,16,16),dtype=object)
    for i,s in enumerate(pst):
        M[sorted_id[i]]+=np.kron(Z[s[:2]],Z[s[2:]])
    return fmpz_mat(M.reshape(126,-1).tolist())


@cache
def families(c,slot):
    L={}
    for w in letters:
        i,j=weight(w[:3-c]);k,l=weight(w[3-c:])
        if slot!=0 and list(w[:3-c])!=sorted(w[:3-c]):continue
        if i-k>1-c:continue
        L.setdefault((i-k,j-l),[]).append(w)
    if slot is None:return list(L.values())
    F=[]
    for v in L.values():
        letters_present=sorted(set(w[slot] for w in v))
        for t in combinations(letters_present,min(2,len(letters_present))):
            F.append([w for w in v if w[slot] in t])
    return F


def alternate(file,r,R):
    with np.load(file,allow_pickle=False) as data:
        scale=1<<(2*int(data['bits']))
        W=[0]*511
        A=[0]*511
        h=[0,0]
        for label in data.files:
            if label in ['bits','B2']:continue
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
            assert len(B)==len(rows)*n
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
        for nm in ['goal','B2']:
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
    y=[a-Fraction(b,scale*1200000**4) for a,b in zip(A,W)]
    return y[t]-sum(abs(q) for i,q in enumerate(y) if i not in (t,0))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    base=Path(__file__).resolve().parent
    start=time.perf_counter()
    R=ids()
    L=[Fraction(s.split()[1]) for s in (base/'cover_maps.log').read_text(encoding='utf-8-sig').splitlines() if s.startswith('exact ')]
    assert len(L)==4
    for a,r,q in zip('acef',('1/3','2/5','433/1000','233/500'),L):
        method=run if a in 'ac' else alternate
        value=method(base/('ratio-'+a+'.npz'),Fraction(r),R)
        assert value==q and value>0
        print('verified',r,value,'seconds',round(time.perf_counter()-start,3),flush=True)
