"""Direct exact one-site check in the normalization of the draft."""
from fractions import Fraction as Q
from itertools import product

def test():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    basis=list(product(range(3),repeat=2))
    def M(i,j,k,l):
        return int((i,j)==(k,l))-Q(i==j and k==l,2)
    inv=[2,1,1]
    assert all(M(0,j,0,l)*inv[l]==(j==l) for j,l in basis)
    def K(i,j,k,l):
        return sum(M(k,j,0,a)*inv[a]*M(0,a,i,l) for a in range(3))
    # Explicit mixed blocks and complementary support.
    for i,j in basis:
        for k,l in basis:
            p=M(k,j,i,l)
            t=K(i,j,k,l)
            if i==j==k==l==0:
                minus,plus=0,1
            elif i*j*k*l:
                minus=int((i,j)==(k,l))-int((i,j)==(l,k))
                plus=int((i,j)==(k,l))
            elif sorted((i,j))==sorted((k,l)) and i*j==0:
                minus=((0,0),(0,1))[i!=0][k!=0]
                plus=((2,-1),(-1,1))[i!=0][k!=0]
            else:
                minus=plus=0
            assert p-t==minus and p+t==plus
    print("SINGLE SITE PASS (all 81 entries, both signs)")

if __name__=='__main__':
    test()
