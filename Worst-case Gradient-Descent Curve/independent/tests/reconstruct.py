"""Reconstruct the twelve sign certificates by integer interpolation.
No code from the coefficient expansion, the source submission or Lean
is imported. The maximum degrees are bounded in the accompanying note.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def point(region,x,y,z):
    # Evaluate the rational multipliers BEFORE clearing denominators.
    if region==1:
        t=F(z,1+2*z)
        q=t+t*t/((1-t)*(1+y))
        X=x
        d=1+2*z
        Q=d*(1+z)*(1+y)
        C=z**2
    elif region==2:
        t=F(1+z,2+z)
        q=t+(1-t)/(1+y)
        X=x
        d=2+z
        Q=d*(1+y)
        C=1
    else:
        assert region==3
        t=F(1+z,2+z)
        q=1+(2*t-1)/((1-t)*(1+y))
        X=F(x,1+x)*(1-t)/(q-1)
        d=2+z
        Q=1+y
        C=z*(1+x)*(1+y+2*z+z*z)
    S=(1+X)/(q-t)
    W=1+(1-q)*S
    T=1+(1+t)*S
    assert 0<t<1 and q>t and W>0
    # Reverse the two scalar recurrences, stopping at the final three indices.
    a=[T]
    u=[T]
    for _ in range(2):
        a.insert(0,q*a[0]-(q+t))
        u.insert(0,t*u[0])
    assert a[0]>=u[0]>=1
    turn=[(b-c)/(b+c) for b,c in zip(a,u)]
    assert turn[2]==0

    def coeff(i,j):
        lo,hi=sorted((i,j))
        if i<j:
            left=(1+u[lo+1])-turn[lo]*(1+u[lo])
            right=a[hi]-1
            if hi<2:
                right-=turn[hi]*(a[hi+1]-1)
        else:
            left=(a[lo+1]-1)-turn[lo]*(a[lo]-1)
            right=u[hi]-1
            if hi<2:
                right-=turn[hi]*(u[hi+1]-1)
        m=left*right/(2*(1+t))
        for k in range(lo+1,hi):
            m*=turn[k]
        return m

    Z=d**3*Q**2*C
    scale=d*d*Q*Z**4*(1+t)*(a[1]+u[1])*(a[0]+u[0])
    values=[]
    for i,j,beta in ((0,2,q),(2,0,t),(1,0,t*(1+q)),(2,1,1-t)):
        value=scale*(2*(q+t)*coeff(i,j)-W*beta)
        assert value.denominator==1
        values.append(value.numerator)
    return values


def coefficients(v):
    # p(1),...,p(D+1) -> monomial coefficients using forward differences.
    basis=[1]
    out=[0]*len(v)
    factorial=1
    for k in range(len(v)):
        c,r=divmod(v[0],factorial)
        assert not r
        for j,a in enumerate(basis):
            out[j]+=a*c
        v=[b-a for a,b in zip(v,v[1:])]
        basis=[a-(k+1)*b for a,b in zip([0]+basis,basis+[0])]
        factorial*=k+1
    return out


def table(reg):
    sizes=[5,18,41]
    vals={}
    for x,y,z in product(*(range(n) for n in sizes)):
        for i,v in enumerate(point(reg,x+1,y+1,z+1)):
            vals[(x,y,z,i)]=v
    for axis,size in enumerate(sizes):
        lines=defaultdict(lambda:[0]*size)
        for ind,v in vals.items():
            lines[ind[:axis]+ind[axis+1:]][ind[axis]]=v
        vals={}
        for idx,row in lines.items():
            for j,a in enumerate(coefficients(row)):
                if a:
                    vals[idx[:axis]+(j,)+idx[axis:]]=a
    result={f"R{reg}-{i+1}":[] for i in range(4)}
    for (x,y,z,i),c in sorted(vals.items()):
        assert c>0
        result[f"R{reg}-{i+1}"].append([x,y,z,c])
    return result


def main():
    p=ArgumentParser()
    p.add_argument("tables",type=Path)
    a=p.parse_args()
    assert coefficients([x**4-9*x+1 for x in range(1,6)])==[1,-9,0,0,1]
    data={}
    for r in (1,2,3):
        d=table(r)
        print("Reconstructed region",r,"counts",[len(v) for v in d.values()],flush=True)
        data.update(d)
    stream=(json.dumps(data,separators=(",",":"),sort_keys=True)+"\n").encode("ascii")
    assert a.tables.read_bytes()==stream
    print("Matched every coefficient by interpolation at 11070 integer triples.")
    print("Tables SHA256",sha256(stream).hexdigest())


if __name__=="__main__":
    main()
