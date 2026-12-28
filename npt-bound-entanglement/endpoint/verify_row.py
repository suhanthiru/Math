"""Integer-only verification of the coupled qubit gaps, with python-flint."""
from row_moments import *
from pathlib import Path
from fractions import Fraction as Q
import gzip,json,sys
Z=flint.fmpz_mat
root=Path(__file__).resolve().parent
def verify(m,c,folder):
    mode='one' if m==3 else 'none'
    fn=folder/('row%d_%d.json.gz'%(m,c))
    a=json.loads(gzip.decompress(fn.read_bytes()))
    assert a['m']==m and a['c']==c and a['mode']==mode
    den=a['den'];w=a['coef']
    assert type(den)==int and den>0 and all(type(x)==int for x in w)
    D=RowMom(m,'gos' if m==3 else 'go')
    E=mat(D.eq);R=mat(D.R)
    assert E.rank()+R.rank()==D.N and (E*R).is_zero()
    u=2**(m+1)
    r=den*mat((c*D.energy-u*D.normal)[None,:])
    scalars=[D.normal]
    if m<3:scalars.append(D.w-D.normal)
    if m==3:scalars.extend(d for d,e in D.eig())
    j=len(scalars)
    assert min(w[:j])>=0
    r-=Z(1,j,w[:j])*mat(np.array(scalars))
    keys=list(D.keys())
    big=0
    for i,cols in a['frames']:
        assert 0<=i<len(keys) and type(i)==int
        T=D.block(*keys[i])
        assert all(type(x)==int and 0<=x<len(T) for x in cols)
        n=len(cols)
        assert n>0
        H=Z(n,n)
        for x in range(n):
            for y in range(x+1):
                H[x,y]=H[y,x]=w[j];j+=1
        p=H.charpoly()
        assert all((-1)**(n-i)*p[i]>0 for i in range(n+1))
        L=T[cols][:,cols,:].reshape(n*n,D.N)
        r-=Z(1,n*n,H.entries())*mat(L)
        big=max(big,n)
    assert len(w)==j
    v=r*R
    print('m',m,'total',D.N,'free',R.rank(),'positive scalars',len(scalars),
          'positive blocks',len(a['frames']),'largest',big,'den bits',den.bit_length(),
          'rank checks ok, nonzero residual',sum(x!=0 for x in v.entries()),flush=True)
    assert v.is_zero()
def constants():
    # Outside factor 2/3 for odd h and at least one for h>=2.
    ratios=[Q(4,3)**h*(1-Q(1,2)**h)*(1 if h%2 else (1-Q(1,2)**h)) for h in (1,2,3)]
    assert min(ratios)>=Q(2,3)
    g=min(Q(1,4*8),Q(1,4)*min(Q(1,8*3),Q(2,3*20)),
          Q(1,2)*min(Q(1,16*9),Q(2,3*50)),Q(2,3*2000))
    assert g==Q(1,3000)
    # Polar estimate for eps <= 1/6000.
    eps=Q(1,6000)
    assert 1-2*eps**2>Q('0.999999')**2
    assert Q(2,1)/(1+Q('0.999999'))<Q('1.000001')
    assert 1+Q('1.000001')*eps**2+4*eps+4*eps**2<Q('1.001')**2
    r=Q('1.001')*eps
    assert Q(7,4)**2>Q(3)
    margin=g-Q(7,4)*r-Q(13,8)*r**2
    assert margin>Q(1,25000)
    print('gap',g,'radius',eps,'coefficient margin exceeds 1/25000',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else root
    t=perf_counter()
    for m,c in [(1,20),(2,50),(3,2000)]:verify(m,c,folder)
    constants()
    print('verified in %.3f seconds'%(perf_counter()-t))
