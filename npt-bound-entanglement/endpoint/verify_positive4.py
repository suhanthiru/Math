"""Integer proof of the positive TN4 inequality. NumPy and python-flint only."""
from verify_single import *

def pure_orbits():
    # Fix the last permutation to identity by simultaneous right action,
    # then quotient by simultaneous conjugation, inversion and site order.
    p=24**np.arange(3,-1,-1,dtype=np.int32)
    a=np.array(monomials(24,4),dtype=np.int32)
    ids=orbit_map()
    N=int(ids.max())+1
    marks=np.full(N,24**4,dtype=np.int32)
    for j,q in enumerate(PER):
        z=np.array([PER.index(ib.comp(g,ib.inverse(q))) for g in PER],dtype=np.int32)
        np.minimum.at(marks,ids[:,j],np.sort(z[a],axis=1)@p)
    assert all(marks<24**4)
    r=np.stack(np.unravel_index(marks,[24]*4),axis=1)
    for g,inv in product(PER,[False,True]):
        z=np.array([PER.index(ib.comp(g,ib.comp(ib.inverse(q) if inv else q,ib.inverse(g)))) for q in PER],dtype=np.int32)
        marks=np.minimum(marks,np.sort(z[r],axis=1)@p)
    return np.unique(marks,return_inverse=True)[1].ravel()

def main(file):
    assert __debug__
    log('file',file,'sha256',hashlib.sha256(file.read_bytes()).hexdigest())
    data=dict(np.load(file,allow_pickle=False))
    z,den,u,v=coefficients(data)
    assert u==v==1 and den>0
    log('denominator bits',den.bit_length())
    L,l=groups(data,z,den)
    assert len(z)==l
    out=np.zeros(6892,dtype=object)
    # Subtract 16 q_4 - 2 p + (Tr C)^2.
    h=int(data.get('margin',1))
    if file.name=='positive4.npz':assert h==1
    else:assert h==1296
    goal(out,den*h,[14,-8,4,-2,1])
    t=np.array([[Z(-den*h)]],dtype=object)
    emit(out,t,ib.gram(3)[[0]].T,ib.gram(2)[[0]].T)
    if h>1:
        A=ib.gram(3)
        V=sum((-1)**sum(p[u]>p[v] for u in range(4) for v in range(u+1,4))*A[i]
              for i,p in enumerate(PER) if p[3]==3)
        S=sum(A[i] for i,p in enumerate(PER) if p[3]==3)
        T=np.zeros((len(monomials(3,4)),1),dtype=object)
        T[monomials(3,4).index((0,1,2,2)),0]=Z(den)
        emit(out,T,np.stack([V,6*A[0]-V,S],axis=1),ib.gram(2)[[0]].T)
        log('extra remainder multiplier',1296,'/',h)
    positive(out,data,L,2)
    m=pure_orbits()
    rem=np.zeros(int(m.max())+1,dtype=object)
    np.add.at(rem,m,out)
    log('pure orbits',len(rem),'nonzero residuals',np.count_nonzero(rem))
    assert not np.any(rem)
    log('verified 16 q_4 >= 2 p - (Tr C)^2 for positive C of rank at most 2')
if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('positive4_plus.npz'))
