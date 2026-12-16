"""Pure integer proof checker for the three-step support classification.

Only the polynomial weights are inputs. Rebuild the two modified
distance-to-gradient inequalities, their null directions, and all
principal minors used in Sylvester's criterion. Uniform strict positivity
follows from a centered expansion, with the coefficient tail bounded
absolutely. No numerical tolerance, SDP solver, or CAS is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


class Poly:
    """An integer polynomial in p and r."""
    def __init__(self,a):
        if isinstance(a,Poly):
            self.c=a.c
        elif isinstance(a,int):
            self.c={(0,0):a} if a else {}
        else:
            assert isinstance(a,dict)
            assert all(len(ij)==2 and min(ij)>=0 and isinstance(v,int) for ij,v in a.items())
            self.c={k:v for k,v in a.items() if v}

    def __add__(self,y):
        c=self.c.copy()
        for k,v in Poly(y).c.items():
            c[k]=c.get(k,0)+v
        return Poly(c)
    __radd__=__add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.c.items()})

    def __sub__(self,y):
        return self+(-Poly(y))

    def __rsub__(self,y):
        return -self+y

    def __mul__(self,y):
        d=Poly(y).c
        c={}
        for (i,j),a in self.c.items():
            for (u,v),b in d.items():
                k=(i+u,j+v)
                c[k]=c.get(k,0)+a*b
        return Poly(c)
    __rmul__=__mul__

    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        a=Poly(1)
        for i in range(n):
            a=a*self
        return a

    def __eq__(self,y):
        return self.c==Poly(y).c


def read(data):
    return Poly({tuple(map(int,k.split(","))):v for k,v in data.items()})


def corners():
    # The target rectangle in (k,h) lies in this rational (p,r) box.
    return (F(80768,100000),F(80801,100000),F(124999,250000),F(125001,250000))


def positive(poly):
    assert poly.c
    m=max(i for i,j in poly.c)
    n=max(j for i,j in poly.c)
    # p=(161569+33X)/200000, r=(125000+Y)/250000; |X|,|Y|<=1.
    assert corners()==(F(161569-33,200000),F(161569+33,200000),
                       F(125000-1,250000),F(125000+1,250000))
    # First expand X, then Y. The common multiplier 200000^m 250000^n
    # clears all the denominators in the translated polynomial.
    block={}
    for (i,j),a in poly.c.items():
        val=a*200000**(m-i)
        for t in range(i+1):
            idx=t,j
            block[idx]=block.get(idx,0)+val*comb(i,t)*161569**(i-t)*33**t
    trans={}
    for (i,j),a in block.items():
        val=a*250000**(n-j)
        for t in range(j+1):
            idx=i,t
            trans[idx]=trans.get(idx,0)+val*comb(j,t)*125000**(j-t)
    center=trans.pop((0,0),0)
    tail=sum(abs(a) for a in trans.values())
    assert center>tail, (m,n,center,tail)
    d=200000**m * 250000**n
    return dict(degrees=[m,n],nonzero_terms=len(poly.c),center=str(F(center,d)),
                tail=str(F(tail,d)),lower=str(F(center-tail,d)),
                tail_ppm_upper=(10**6*tail+center-1)//center)


def check(rec,*,check_normalization=True):
    endpoint=rec["long_from_zero"]
    assert endpoint in {2,3}
    use={(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(0,endpoint),(3,1),
         (3,4),(4,0),(4,1),(4,2),(4,3)}
    assert len(rec["weights"])==len(use)
    lam={(i,j):read(coeffs) for i,j,coeffs in rec["weights"]}
    assert set(lam)==use, "support"
    p=Poly({(1,0):1})
    r=Poly({(0,1):1})
    h=1+r
    b=p+r
    A=p**3+h*(1+p+p**2)
    # D is the common denominator of the weights. U is D divided
    # by p^6. Neither division nor inversion is required below.
    D=read(rec["denominator"])
    assert D==(3*p**6*r*(p*p+p+1) if endpoint==2 else 6*p**7*r*(1-r)*(p*p+p+1))
    assert all(i>=6 for i,j in D.c)
    U=Poly({(i-6,j):c for (i,j),c in D.c.items()})
    assert p**6*U==D
    bounds={"D":positive(D)}
    for (i,j),w in lam.items():
        bounds["weight_"+str(i)+str(j)]=positive(w)
    # Check the two selected free weights in each construction.
    if check_normalization:
        assert lam[1,0]*(3 if endpoint==2 else 6)==D
        assert (3*lam[4,3]==D if endpoint==2 else lam[4,3]==2*D)
    for i in range(5):
        assert sum(w for (a,z),w in lam.items() if i==a)==sum(
            w for (a,z),w in lam.items() if i==z), "balance"
    # The basis is (x0,e0,e1,e2,e3) in one coordinate.
    J=range(5)
    X=[[Poly(int(i==j)) for i in J] for j in J]
    G=X[1:]+[[Poly(0)]*5]
    X=X[:1]
    for k in range(3):
        X.append([x-h*u for x,u in zip(X[k],G[k])])
    X.append([Poly(0)]*5)
    M=[[Poly(0) for i in J] for j in J]
    def add(c,y,z):
        for i in J:
            for j in J:
                M[i][j]+=c*y[i]*z[j]
    def square(c,y):
        add(c,y,y)
    def minus(y,z):
        return [a-b for a,b in zip(y,z,strict=True)]
    # D*b^2 times the strengthened target. A=p^3 a and
    # (p e0-e1)/b is the normalized oscillating amplitude.
    square(D*b**2,X[0])
    square(-U*A**2*b**2,G[3])
    square(U*A**2*r**6-D,minus([p*z for z in G[0]],G[1]))
    # Subtract weighted raw slacks at k=(1-p)/(1+r).
    for (i,j),w in lam.items():
        t=minus(X[i],X[j])
        u=minus(G[i],G[j])
        add(w*b**2,t,G[j])
        add(w*b**2,G[j],t)
        square(w*b**2,u)
        square(w*b*(1-p),minus(t,u))
    for i in J:
        for j in J:
            assert M[i][j]==M[j][i]
    for z in [[A,1,p,p**2,p**3],[1,1,-r,r**2,-r**3]]:
        assert all(sum(M[i][j]*z[j] for j in J)==0 for i in J), "kernel"
    # The e0,e1 coordinates of these two vectors have determinant
    # -(p+r). Their span complements the x0,e2,e3 coordinate space.
    a,c,d=M[0][0],M[0][3],M[0][4]
    e,f,g=M[3][3],M[3][4],M[4][4]
    for j,delta in enumerate([a,a*e-c*c,a*e*g+2*c*d*f-a*f*f-e*d*d-g*c*c]):
        try:
            bounds["minor_"+str(j+1)]=positive(delta)
        except AssertionError as failure:
            raise AssertionError("minor_"+str(j+1)) from failure
    return dict(nonadjacent=[[0,endpoint],[3,1]],verified=len(bounds),bounds=bounds)


def necessity():
    lo,hi,rl,ru=corners()
    eps=F(1,2**18)
    h0=F(3,2)-eps
    h1=F(3,2)+eps
    assert rl<h0-1 and ru>h1-1
    assert lo<1-F(5,39)*h1 and 1-F(16,125)*h0<hi
    assert 0<rl<ru<lo<hi<1
    a=lambda p,r:1+(1+r)*(1/p+1/p**2+1/p**3)
    alpha=lambda p,r:(1+1/p+1/p**2)/r
    assert F(7997,1000)<a(hi,rl)<a(lo,ru)<F(8004,1000)
    assert F(7538,1000)<alpha(hi,ru)<alpha(lo,rl)<F(7543,1000)
    assert F(1307,1000)<lo+rl<hi+ru<F(1309,1000)
    # In the first perturbation of the supplement take t=6 and eta=1/8.
    al,au=F(7997,1000),F(8004,1000)
    cl,cu=F(7538,1000),F(7543,1000)
    bl,bu=F(1307,1000),F(1309,1000)
    t=6
    eta=F(1,8)
    H=1+cu**2/t**2
    assert hi*eta*H<cl*rl*(1-ru)
    assert bu*eta*H<al-cu
    gain=bl*eta*(2*(al-cu)-bu*eta*H)
    loss1=t*t*(1-rl**6*al**2)
    loss2=au**2-ru**(-6)
    assert loss1<F(3,100) and loss2<F(7,100) and gain>F(78,1000)
    return dict(gain_lower=str(gain),first_cost_upper=str(loss1),second_cost_upper=str(loss2))


def main():
    ap=ArgumentParser()
    ap.add_argument("--weights",type=Path,
        default=Path(__file__).resolve().parent.parent/"results"/"sparse_weights.json")
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    data=json.loads(a.weights.read_bytes())
    assert [row["long_from_zero"] for row in data]==[2,3]
    out=dict(necessity=necessity(),certificates=[check(d) for d in data])
    print(out["necessity"])
    for z in out["certificates"]:
        print(z["nonadjacent"],"positive polynomials",z["verified"])
        for key,v in z["bounds"].items():
            print(key,v["degrees"],"ppm",v["tail_ppm_upper"],"lower",float(F(v["lower"])))
    if a.out:
        a.out.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
