"""Exact arithmetic behind orthant.tex and the odd neighborhood cuts."""
from fractions import Fraction as F
from itertools import product


def check(x):
    if not x:
        raise ArithmeticError("invalid inequality")


def trace_data(coef,q):
    # L is a linear combination of uu', vv', (u-v)(u-v)'.
    r=F(1,2)-q
    gram=((1,r,1-r),(r,1,r-1),(1-r,r-1,2-2*r))
    tr=sum(coef[i]*gram[i][i] for i in range(3))
    norm=sum(coef[i]*coef[j]*gram[i][j]**2 for i,j in product(range(3),repeat=2))
    return tr,norm-tr**2/5


def coeffs(y):
    # Interpolation is exact: the Gram entries have degree <=1.
    x0,x1,x2=y
    b=(x2-2*x1+x0)/2
    return x0,x1-x0-b,b


def orthant():
    t=F(2,5)
    h,l=2*t/(1+t),(1-t)/t
    check((1+t)/t==F(7,2) and t/(1-t)==F(2,3))
    check((h,l)==(F(4,7),F(3,2)))
    cases=[
        ((1-h,1,1),F(5,2)-h,F(245,3788),[F(947,490),F(142,35),F(242,35)]),
        ((1+l,1+l,1),F(5,2)+F(3,2)*l,F(125,1908),[F(477,40),F(-33,10),F(257,10)])]
    for coef,upper,c,target in cases:
        data=[trace_data(coef,q) for q in range(3)]
        check(list(coeffs([w for _,w in data]))==target)
        d=[tr-upper for tr,_ in data]
        check(coeffs(d)==(F(1,2) if c==cases[0][2] else F(5,4),2,0))
        vals=[(tr-upper)**2-2*c*w for tr,w in data]
        a,b,e=coeffs(vals)
        check(a==0 and b>0 and e>0)
        print(f"E >= {c}, residual = ({b}) q + ({e}) q^2")
    check(cases[1][2]>cases[0][2]>F(1,16))
    check(4*cases[0][2]==F(245,947))
    check(2**5<33 and 4*10==40)
    print("PASS for both orthant cases, unordered non-antipodal PP moment >= 245/947")


def graph():
    # If e=33, degrees sum to 66, all degrees 2. Components are odd
    # cycles of length >=5. The maximal independent set takes (n-1)/2
    # from each. For 1 or 3 components, the necessary expansion rules
    # alone need checking separately.
    def odd_partitions(total,least=5):
        if total==0:
            yield ()
        for size in range(least,total+1,2):
            for rest in odd_partitions(total-size,size):
                yield (size,)+rest
    possible=[]
    for part in odd_partitions(33):
        alpha=sum(v//2 for v in part)
        if alpha>15:
            continue
        possible.append(part)
    print("33-edge cycle profiles surviving alpha<=15:",possible)
    check(all(len(part) in (3,5) for part in possible))
    check((11,11,11) in possible)
    # From 43 + s - |N(S)| <= cap for 1<=s<=15.
    for s in range(1,16):
        cap=min(42,41 if 5+s>=18 else 42,40 if 5+s>=19 else 42)
        check(43+s-cap==s+1+(s>=13)+(s>=14))
    print("PASS for conditional neighborhood cut arithmetic")


if __name__=="__main__":
    orthant()
    graph()
