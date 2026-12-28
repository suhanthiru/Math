"""Two affine certificates on an interval, at a first crossing and at stationarity."""
from integer_euler import verify_pair,F,Path
from hashlib import sha256


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    files=[Path(__file__).resolve().with_name('euler-'+s+'.npz') for s in 'abcd']
    for p in files:print(p.name,sha256(p.read_bytes()).hexdigest())
    a=F(233,500)
    mu=F(3,100000)
    assert mu*(1+a*a)<F(59,1000000)
    for right,first,L in [(F(473,1000),True,files[:2]),(F(547,1000),False,files[2:])]:
        verify_pair(L,[a,right],mu,first)
        print('first crossing' if first else 'stationary','excluded on',a,'to',right,'at level',mu)
