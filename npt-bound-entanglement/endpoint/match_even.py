"""Compare the exact positive tests and prove a quantitative strictness margin.

This small companion checks the ordering and positivity of the difference.
The three identities themselves are checked with verify_single.verify.
"""
from verify_single import coefficients,groups,Path,SINGLE,STRONG,np,hashlib,verify
from verify_even import COEF
import sys
HERE=Path(__file__).resolve().parent
def get(name,a):
    p=HERE/name
    print(name,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
    d=dict(np.load(p,allow_pickle=False))
    z,den,u,v=coefficients(d)
    assert tuple(d['a'])==a and u==v==1
    return d,z,den
def match(d,e):
    def keys(x):return {k for k in x if k in ('labels','eq') or k.startswith(('J','W'))}
    K=keys(d)
    assert K==keys(e) and len(d['labels'])==600 and len(d['eq'])==178
    for k in K:assert d[k].dtype==e[k].dtype and np.array_equal(d[k],e[k])
    print('matched',len(K),'arrays',flush=True)
def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    d,z,D=get('even4.npz',COEF)
    b,_,_=get('single_strong.npz',STRONG)
    s,w,H=get('single4.npz',SINGLE)
    match(d,b);match(d,s)
    assert len(z)==len(w)==19069+178
    k=75000
    # k times 864 E, minus 32 times 27(2p-3P1). Common denominator D*H.
    x=[k*i*H-32*j*D for i,j in zip(z,w)]
    L,l=groups(d,x,D*H)
    assert l==19069 and sum(map(len,L))==600
    print('E >= (2p-3P1)/75000. All 600 difference blocks strictly positive.')
    if '--plain' in sys.argv:verify(HERE/'single4.npz',expected=SINGLE)
if __name__=='__main__':main()
