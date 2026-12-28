"""Check one exact physical tensor times the qubit word 00001."""
from phys_tensor5 import *
import json
@cache
def matrices():
    P=json.loads(Path('physical-pivots.json').read_text(encoding='ascii'))
    result={}
    for key,M in P.items():
        L=tuple(tuple(map(int,key[i:i+3])) for i in range(0,len(key),3))
        assert L==tuple(sorted(L)) and len(L)==4 and L in smallL(0)+smallL(1)
        U=np.array(M,dtype='i8')
        I,E,d=frame(L)
        assert U.shape==(len(I),len(I)) and np.array_equal(U.T,U)
        unitary_check(L,U)
        result[L]=U,sp.csr_matrix(E),d
    assert len(result)==10
    return result
def scale():
    return lcm(*(d*d for U,E,d in matrices().values()))
def peak():
    q=scale()
    return max(maxint(U)*rowbound(E)**2*(q//(d*d)) for U,E,d in matrices().values())
@cache
def populate():
    # For every allowed sorted source index, read its ket and bra indices
    # in the unique sorted physical label tuple. Missing blocks are zero.
    A=model(3,5);T=rows_in(4)
    groups=d0+d1
    m=np.array([groups.index(A.tags[int(j)][0]) for j in inputs()],'i4')
    ket=np.array([A.tags[int(j)][1] for j in inputs()],'i4')
    bra=np.array([A.tags[int(j)][2] for j in inputs()],'i4')
    C=m[T]
    result={}
    for L in matrices():
        order=np.argsort([groups.index(l) for l in L],kind='stable')
        F=np.array([groups.index(L[j]) for j in order])[:,None]
        J=np.flatnonzero(np.all(C==F,axis=0))
        X=T[np.argsort(order)][:,J]
        assert len(J) and all(np.all(m[x]==groups.index(l)) for x,l in zip(X,L))
        result[L]=J,np.ravel_multi_index(ket[X],dx(L)),np.ravel_multi_index(bra[X],dx(L))
    return result
def tensor(p):
    h=scale()
    u=np.zeros(nall(4),'i8')
    for L,(U,E,d) in matrices().items():
        assert p*rowbound(E)<2**62 and p*p<2**62
        V=(E@(U%p))%p
        Z=(E@V.T)%p
        J,a,b=populate()[L]
        u[J]=(Z[a,b]*((h//(d*d))%p))%p
    return u
def limit(i):
    M=localchange(i)[2]
    c=int(abs(M).sum(axis=1).max())
    h=1
    if i!=5:
        h=max(rowbound(H) for L in chartsP(i) for l,H in allcolors(i,L)[1])
    return peak()*(c**4)*(h**2)
def moduli(target,start=67000001):
    p=start;v=1
    while v<=target:
        if fmpz(p).is_prime():
            yield p
            v*=p
        p+=2
def verify_tensor():
    if not __debug__:raise RuntimeError('Enable assertions')
    t=perf_counter()
    print('physical blocks',len(matrices()),'scale',scale(),'integer peak bound',peak(),'time',round(perf_counter()-t,2),flush=True)
    bound={}
    for i in (0,5,1,2,3,4):
        bound[i]=limit(i)
        print('chart',i,'bound',bound[i],'moduli',len(list(moduli(bound[i]))),'time',round(perf_counter()-t,2),flush=True)
    product=1
    for p in moduli(max(bound.values())):
        u=tensor(p)
        checked=[]
        for i,w in bound.items():
            if product>w:continue
            Y=convert(u,i,p)
            for j,L,l,S in failures(Y,i,p,True):
                raise ArithmeticError((p,j,L,l,S if j==5 else S[:3]))
            checked.append(i)
        product*=p
        print('prime',p,'checked',checked,'bits',product.bit_length(),'seconds',round(perf_counter()-t,2),flush=True)
    assert product>max(bound.values())
    print('all five Gram conditions and physical partial trace verified',flush=True)
if __name__=='__main__':verify_tensor()
