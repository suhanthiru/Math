"""Directed rational enclosures of the smoothed one-dimensional trajectories.

Each square root is enclosed using integer square roots. The update is
evaluated by interval arithmetic without using the asserted rate, strictness,
nonexpansion or monotonicity to tighten intermediate enclosures.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def sqrt_interval(z,den):
    k=isqrt((z.numerator*den*den)//z.denominator)
    l,u=Q(k,den),Q(k+1,den)
    assert 0<=l and l*l<=z<u*u
    return l,u


def radius(a,b,eps,den):
    assert a<=b
    low=0 if a<=0<=b else min(a*a,b*b)
    high=max(a*a,b*b)
    return sqrt_interval(low+eps*eps,den)[0],sqrt_interval(high+eps*eps,den)[1]


def smooth_grad(a,b,tau,eps,mu,L,den):
    l1,u1=radius(a+tau,b+tau,eps,den)
    l2,u2=radius(a-tau,b-tau,eps,den)
    return mu*a+(L-mu)*(l1-u2)/2, mu*b+(L-mu)*(u1-l2)/2


def first(n,h,k):
    p=1-k*h
    assert p>0
    tau=p**n/(p**n+h*sum(p**j for j in range(n)))
    return tau if tau>abs(1-h)**n else None


def check(n,h,k,L,R,tau,bits):
    eps=tau/2**bits
    mu=k*L
    precision=eps.denominator.bit_length()+4*n+176
    den=2**precision
    l=u=x=R
    for i in range(n+1):
        raw=mu*x+(L-mu)*min(tau,max(x,-tau))
        v,w=smooth_grad(l,u,tau,eps,mu,L,den)
        assert v<=w
        eta=eps*(L-mu)/2
        assert x-i*h*eta/L<=l<=u<=x+i*h*eta/L
        if i==n:
            assert raw==L*tau and x==tau
            assert raw-(1+n*h)*eta<=v<=w<raw and v>0
            assert (w-v)*2**80 < raw-w
            return precision,raw-w,raw-v
        x=x-h/L*raw
        l,u=l-h/L*w,u-h/L*v


def main():
    ap=ArgumentParser()
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    cases=Counter()
    high=0
    ex=[]
    for n in [1,2,3,7,14,21]:
        for k in map(Q,["0","1/1099511627776","1/4","2/3","1099511627775/1099511627776"]):
            for h in map(Q,["1/1048576","1/2","1","6/5","4/3","3/2","5/3","7/4"]):
                if 1-k*h<=0:
                    continue
                rate=first(n,h,k)
                if not rate:
                    continue
                cases["inputs"]+=1
                if h>1:
                    cases["above_one"]+=1
                for L,R in [(Q(1),Q(1)),(Q(17,5),Q(3,11))]:
                    last=None
                    for bits in (16,40,96):
                        precision,a,b=check(n,h,k,L,R,rate*R,bits)
                        assert last is None or b<last
                        last=a
                        high=max(precision,high)
                        cases["trajectories"]+=1
                        cases["sqrt_intervals"]+=4*(n+1)
                        if (n,h,k,L)==(3,Q(4,3),Q(1,4),1):
                            ex.append({"epsilon_over_tau":"1/"+str(2**bits),
                                       "deficit_lower":str(a),"deficit_upper":str(b)})
    assert len(ex)==3
    data=dict(counts=cases,max_binary_places=high,sample_n3_h4over3_k1over4=ex)
    print(cases,"maximum places",high)
    if args.out:
        args.out.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
