"""Coefficient certificate for deleting the star-to-terminal comparison.

Only integer polynomial operations, no division, factoring, external data,
or sampling in the sign proof. Monomial keys are triples of exponents.
Run this file with Python. --emit writes the complete integer tables.
"""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
import json


if not __debug__:
    raise RuntimeError("Assertions are required")


class Z:
    def __init__(self,d):
        self.d={k:c for k,c in d.items() if c}

    def __neg__(self):
        return Z({k:-v for k,v in self.d.items()})

    def __add__(self,b):
        d=self.d.copy()
        for k,v in zz(b).d.items():
            d[k]=d.get(k,0)+v
        return Z(d)

    def __sub__(self,b):
        return self+(-zz(b))

    def __rsub__(self,b):
        return zz(b)+(-self)

    def __mul__(self,b):
        d={}
        terms=zz(b).d.items()
        for (i,j,k),v in self.d.items():
            for (I,J,K),w in terms:
                key=(i+I,j+J,k+K)
                d[key]=d.get(key,0)+v*w
        return Z(d)

    def __pow__(self,n):
        assert type(n)==int and n>=0
        p=zz(1)
        for _ in range(n):
            p=p*self
        return p

    __radd__=__add__
    __rmul__=__mul__


def zz(a):
    if type(a)==int:
        return Z({(0,0,0):a})
    assert isinstance(a,Z)
    return a


def inputs(reg,x,y,z):
    # t = a/d, q = P/Q, S = B/C.
    # x,y,z are nonnegative. In region 1 and 3 require z>0.
    if reg==1:
        a=z
        d=1+2*z
        Q=d*(d-a)*(1+y)
        P=a*(d-a)*(1+y)+a**2
        B=Q*(1+x)
        C=a**2
    elif reg==2:
        a=1+z
        d=2+z
        Q=d*(1+y)
        P=a*(1+y)+1
        B=Q*(1+x)
        C=1
    else:
        assert reg==3
        a=1+z
        d=2+z
        Q=1+y
        P=Q+z
        B=(z*d*(1+x)+x*Q)*Q
        C=z*(1+x)*(d*P-a*Q)
    return a,d,P,Q,B,C


def polynomials(reg,x,y,z):
    a,d,P,Q,B,C=inputs(reg,x,y,z)
    h=a+d
    b=d*P+a*Q
    W=Q*C+(Q-P)*B
    T=d*C+h*B
    A1=P*T-b*C
    A2=P*A1-b*Q*C
    T1=a*T
    T2=a*T1
    # Use Z as a common denominator
    Z=d**3*Q**2*C
    W=W*d**3*Q
    T=T*d**2*Q**2
    A1=A1*d**2*Q
    A2=A2*d**2
    T1=T1*d*Q**2
    T2=T2*Q**2
    L=A1-T1
    M=A1+T1
    F=A2-T2
    G=A2+T2
    J=(Z+T1)*G-(Z+T2)*F
    K=(A1-Z)*G-(A2-Z)*F
    u=J*L*(T-Z)
    v=K*L*(T-Z)
    w=K*((T1-Z)*M-L*(T-Z))
    q=((T-Z)*M-L*(A1-Z))*(T-Z)*G
    n=h*W*Z*M*G
    return [d*b*u-n*d*P,d*b*v-n*a*Q,d*b*w-n*a*(Q+P),d*b*q-n*(d-a)*Q]


def crosscheck(reg,x,y,z):
    a,d,P,Q0,B,C=inputs(reg,x,y,z)
    t,q,S=Q(a,d),Q(P,Q0),Q(B,C)
    T=1+(1+t)*S
    W=1+(1-q)*S
    a1=q*T-q-t
    a2=q*a1-q-t
    t1=t*T
    t2=t*t1
    e=(a1-t1)/(a1+t1)
    f=(a2-t2)/(a2+t2)
    A=1+t1-f*(1+t2)
    B1=a1-1-f*(a2-1)
    H=1+t
    multipliers=[A*e*S,B1*e*S,B1*((t1-1)-e*(T-1))/H,((T-1)-e*(a1-1))*S]
    want=[q,t,(1+q)*t,1-t]
    den=d**3*Q0**2*C
    factor=d**2*Q0*den**4*H*(a1+t1)*(a2+t2)
    assert factor>0
    assert polynomials(reg,x,y,z)==[
        factor*((q+t)*m-W*u) for m,u in zip(multipliers,want)]


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--emit",type=Path,help="new .json file for full coefficients")
    p.add_argument("--check",type=Path,help="compare the complete coefficient list")
    a=p.parse_args()
    x=Z({(1,0,0):1})
    y=Z({(0,1,0):1})
    z=Z({(0,0,1):1})
    assert (x**2-y**2-(x-y)*(x+y)).d=={}
    assert (x-z).d[(0,0,1)]==-1 and (1+z).d[(0,0,0)]==1
    tables={}
    total=0
    for reg in (1,2,3):
        pp=polynomials(reg,x,y,z)
        counts=[]
        for index,v in enumerate(pp):
            table=sorted([*k,c] for k,c in v.d.items())
            assert table and all(c>0 for _,_,_,c in table)
            tables[f"R{reg}-{index+1}"]=table
            counts.append(len(table))
            total+=len(table)
        print("Region",reg,"positive coefficient counts",counts)
        for x0,y0,z0 in product((0,1,4),(0,2,11),(1,3,7)):
            crosscheck(reg,x0,y0,z0)
    output=(json.dumps(tables,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")
    print("Twelve polynomials,", total,"positive coefficients, no negative ones.")
    print("Tables SHA256",sha256(output).hexdigest())
    if a.check:
        assert a.check.read_bytes()==output
    if a.emit:
        with a.emit.open("xb") as f:
            f.write(output)


if __name__=="__main__":
    main()
