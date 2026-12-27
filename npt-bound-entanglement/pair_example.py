"""Exact check of the obstruction in Mishra and Senthilkumar §5.
In this basis the reference is |00>+|11>, after exchanging 0 and 1
on the second site of both parties. Integer form P here is scaled by 4.
"""
from audit_pair import build
from itertools import product


def check():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    D,m,r=build(3)
    # The four binary pair labels 00,01,10,11 have qutrit indices 0,1,3,4.
    v={(1,3):2,(0,0):3,(0,4):1,(4,0):1,(4,4):3,(3,1):2}
    norm=0
    energy=0
    for i,j in product(range(9),repeat=2):
        a=sum(z*m(k,j,i,l) for (k,l),z in v.items())
        b=sum(z*r(k,j,i,l)(1,0) for (k,l),z in v.items())
        assert 9*b+11*D(1,0)*a==0
        norm+=v.get((i,j),0)**2
        energy+=v.get((i,j),0)*a
    assert norm==28 and energy==4*9
    assert 9**2-11**2==-40
    print('UNCORRECTED TEST: generalized eigenvalue -11/9, tensor square 121/81')


if __name__=='__main__':
    check()
