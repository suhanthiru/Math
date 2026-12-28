"""Exact single-excitation family checks. Python >= 3.10. No dependencies."""
from fractions import Fraction as F
from qc_codes import dyads,slice_Q,delta,q,energy
from collections import Counter

def W(x,y,n):
    return [(x,)*j+(y,)+(x,)*(n-1-j) for j in range(n)]

def matrix(n,r):
    A=[[(0,)*n],W(0,2,n)]
    B=[W(2,0,n),[(2,)*n]]
    X=[[(2,)*n],W(2,1,n)]
    Y=[W(1,2,n),[(1,)*n]]
    for U,V in [(A,X),(B,Y)]:
        L=[a+b for a,b in zip(U,V)]
        assert len(set(sum(L,[])))==2*n+2
    C=Counter()
    for U,V,t in ((A,B,1),(X,Y,1),(A,Y,r),(X,B,1/r)):
        for pair,a in dyads(U,V).items():C[pair]+=a*t
    assert len(C)==8*n
    assert sum(z**2 for z in C.values())==2*n*(r+1/r)**2
    return C

def poly(n,a,b):
    return (-F(1,4)+(7*n-3)*a/4+b,
            -1+(2*n+1)*a+(4*n-1)*b,
            -1+2*a+2*n*b)

def direct(n,r):
    a=r*r;b=F(1,2**(n-1))/a
    C=matrix(n,r)
    num=energy(C)
    assert F(num,2**n)==2*n*(a+b)
    A,B,E=poly(n,a,b)
    assert (n-1)*a<1
    # Exact coefficients in the complex monomial basis.
    d=-F(1,2)+(2*n-1)*a+b
    e=(3*n-1)*a+2*b
    f=-1+F(4*n+1,2)*a+F(8*n-3,2)*b
    g=-(a+b)/2
    D=[[0]*6 for _ in range(6)]
    for j,z in enumerate([d,e,f,d,f,E]):D[j][j]=z
    D[1][5]=D[5][1]=g
    assert (2*d+e)/4==A and f-g==B
    for i in range(n):
        Q=slice_Q(C,i)
        assert q(Q)==num
        assert delta(Q)==[[z*2**n for z in row] for row in D]
    print('n',n,'terms',len(C),'slices',n,'q',F(num,2**n),'upper coefficients',A,B,E)

def main():
    a=F(1,144);b=F(9,512)
    A,B,E=poly(14,a,b)
    assert (A,B,E)==(-F(311,4608), F(775,4608),-F(569,1152))
    c=F(1,30)
    det=(A+c)*(E+c)-(B/2+c)**2
    assert det==F(275177,141557760)>0 and A+c<0
    assert max(F(49,64),F(32,49))*F(14,13)<1
    print('Shifted determinant',det,'strict sign and geometric factor checks passed')
    for n in [14,15,16,19,24,32]:
        direct(n,F(1,12)*F(7,8)**(n-14))
    print('All exact regression checks passed. The proof for every n >= 14 is analytic.')

if __name__=='__main__':main()
