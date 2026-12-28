"""Verify Conjecture QC fails at 32 copies. Python >= 3.10, no dependencies."""
from fractions import Fraction as F
from qc_codes import cat_tags,build,dyads,slice_Q,delta,q,energy

def bound(D):
    a=[D[j][j]+sum(abs(D[j][i]) for i in range(6) if i!=j) for j in range(6)]
    p=max(a[0],a[3])
    assert p<0
    b=max(a[1],0)
    return max(F(p,2)+F(b,4), F(max(a[2],a[4]),2), a[5])

def main():
    n=32
    u,v=build(cat_tags(n))
    for a,b in [u,v]:
        assert len(a)==len(b)==len(set(a))==len(set(b))==64
        assert set(a).isdisjoint(b)
    print('Both frame Gram matrices are 64 I_2. Rank 2 and squared Frobenius norm 8192.')
    C=dyads(u,v)
    assert len(C)==8192 and set(C.values())=={1}
    z=energy(C)
    assert F(z,2**n)==F(417,2048)
    print('Energy',F(z,2**n))
    Q0=slice_Q(C,0)
    D0=delta(Q0)
    for name,M in [('Scaled Q',Q0),('Scaled delta',D0)]:
        print(name)
        for row in M:print(*row)
    for i in range(n):
        Q=slice_Q(C,i)
        assert Q==Q0 and q(Q)==z
        D=delta(Q)
        assert D==D0
        b=bound(D)/2**n
        assert b==-F(46685191,536870912)<-F(1,12)
    print(n,'slices checked. Delta <=',b,'< -1/12.')
    print('Conjecture QC fails. The uncompressed energy is positive.')

if __name__=='__main__':main()
