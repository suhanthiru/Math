"""A different proof of both sparse certificates by evaluation and interpolation.

This file is standalone. It has no polynomial arithmetic dependency and
uses the second (lower curvature) form of the directed interpolation tests.
The matrix is reconstructed by evaluating scalar quadratic forms, then
polarizing. All divisions have been cleared. The evaluation grid is used for
polynomial identities and an exact change of basis, not as a sampling test.
"""
from argparse import ArgumentParser
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
n=14
G=range(n+1)


def unpack(table):
    terms=[(*map(int,k.split(",")),v) for k,v in table.items()]
    assert all(0<=i<=9 and 0<=j<=6 and type(c) is int for i,j,c in terms)
    return terms


def node(option,data,p,r):
    # Contributions are h*b^2 times the common weight denominator times
    # the scalar identity. Evaluate even at zero without a field inversion.
    h=1+r
    b=p+r
    g=p**3+h*(1+p+p*p)
    if option==2:
        u=3*r*(p*p+p+1)
    else:
        u=6*p*r*(1-r)*(p*p+p+1)
    den=u*p**6
    vals=[sum(a*p**i*r**j for i,j,a in d) for d in data.values()]
    a=dict(zip(data,vals))
    assert a[(-1,-1)]==den
    a.pop((-1,-1))
    assert all(sum(c for (i,j),c in a.items() if i==m)==
               sum(c for (i,j),c in a.items() if j==m) for m in range(5)), "balance"
    def form(y):
        d,e0,e1,e2,e3=y
        e=[e0,e1,e2,e3,0]
        x=[d,d-h*e0,d-h*(e0+e1),d-h*(e0+e1+e2),0]
        res=h*(den*b*b*d*d-u*g*g*b*b*e3*e3
               -(den-u*g*g*r**6)*(p*e0-e1)**2)
        for (i,j),c in a.items():
            t=x[i]-x[j]
            v=e[i]-e[j]
            # -h b^2 Q with all function values zero.
            res+=c*(2*h*b*b*e[j]*t+(1-p)*b*b*t*t+b*(h*v-(1-p)*t)**2)
        return res
    basis=[[int(i==j) for j in range(5)] for i in range(5)]
    add=lambda x,y:[a+b for a,b in zip(x,y,strict=True)]
    diag=[form(t) for t in basis]
    for w in [[g,1,p,p*p,p**3],[1,1,-r,r**2,-r**3]]:
        base=form(w)
        assert all(form(add(w,t))-base-z==0 for t,z in zip(basis,diag)), "kernel"
        assert base==0
    # Twice the restricted symmetric matrix, six independent entries.
    for i,j in ((0,0),(0,3),(0,4),(3,3),(3,4),(4,4)):
        vals.append(form(add(basis[i],basis[j]))-diag[i]-diag[j])
    return vals


def transform(left,right,scale):
    # Substitute z=(left+right*t)/(scale*(1+t)) in each Lagrange basis
    # polynomial at nodes 0,...,n. Multiply by n! * (scale*(1+t))^n.
    out=[]
    for j in G:
        coef=[(-1)**(n-j)*comb(n,j)]
        for i in G:
            if i==j:
                continue
            a=left-scale*i
            b=right-scale*i
            coef=[a*x+b*y for x,y in zip(coef+[0],[0]+coef)]
        assert len(coef)==n+1
        out.append(coef)
    return list(zip(*out))


def run(table):
    option=table["long_from_zero"]
    coords={(-1,-1):unpack(table["denominator"])}
    coords.update({(i,j):unpack(d) for i,j,d in table["weights"]})
    assert len(table["weights"])==13
    assert set(coords)=={(-1,-1),(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),
                         (0,option),(3,1),(3,4),(4,0),(4,1),(4,2),(4,3)}, "support"
    # Every coefficient of each evaluated scalar quadratic form has degree
    # <=11 separately in p and r. The two apparent cubic terms in p
    # combine as (1-p)b^2 + b(1-p)^2 = (1-p)bh.
    # Polarization against either prescribed zero mode adds
    # at most 3. The restrictions have degree <=11 as well.
    values=[[node(option,coords,p,r) for r in G] for p in G]
    P=transform(80768,80801,100000)
    R=transform(124999,125001,250000)
    m=len(values[0][0])
    tmp=[[[sum(P[i][p]*values[p][r][k] for p in G) for k in range(m)] for r in G] for i in G]
    positives=0
    matrices=0
    for i in G:
        for j in G:
            coeffs=[sum(R[j][r]*tmp[i][r][k] for r in G) for k in range(m)]
            assert all(c>0 for c in coeffs[:-6]),(option,i,j)
            positives+=len(coeffs)-6
            a,b,c,d,e,f=coeffs[-6:]
            # Check all seven principal minors of this coefficient matrix.
            assert a>0 and d>0 and f>0
            assert a*d>b*b and a*f>c*c and d*f>e*e, "minor_2"
            assert a*d*f+2*b*e*c>a*e*e+d*c*c+f*b*b, "minor_3"
            matrices+=1
    return dict(endpoint=option,nodes=len(G)**2,strict_scalar_coefficients=positives,
                positive_definite_coefficient_matrices=matrices)


def main():
    ap=ArgumentParser()
    ap.add_argument("--weights",type=Path,
        default=Path(__file__).resolve().parent.parent/"results"/"sparse_weights.json")
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    data=json.loads(a.weights.read_bytes())
    assert [t["long_from_zero"] for t in data]==[2,3]
    out=[run(t) for t in data]
    print(out)
    if a.out:
        a.out.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
