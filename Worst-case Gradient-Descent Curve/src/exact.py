"""Generate and replay exact rational and real-algebraic SDP certificates."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sympy as sp

from algebraic import Element, select_root, encode
from certificate import make_dual, check_open_end
from replay import replay
from target import branches, check_examples, trajectory

z = sp.Symbol('z')


def auxiliary(n,h,k):
    """Find a balanced pair. Use rational polynomial coefficients throughout."""
    p, r = 1-k*h, h-1
    a,c = branches(n,h,k)
    if a == c:
        return p,h
    if a > c:
        S = sum(p**(-j) for j in range(1,n+1))
        R = select_root(z**n*(1+(1+z)*S)-1, Q(0), min(Q(1),p))
        return p,1+R
    v = select_root(r**n*(1+h*sum(z**j for j in range(1,n+1)))-1,Q(0),1/r)
    return 1/v,h


def optimal(n,k):
    """Compute the exact algebraic switch at a prescribed rational kappa."""
    p = 1-k*(1+z)
    P = z**n*(p**n+(1+z)*sum(p**j for j in range(n)))-p**n
    r = select_root(P,Q(0),(1-k)/(1+k))
    return 1+r


def write_pair(path,n,h,k,at_switch=False):
    if at_switch:
        h = optimal(n,k)
    p,H = auxiliary(n,h,k)
    root = next((v.root for v in [h,p,H] if isinstance(v,Element)),None)
    d,lam,sq = make_dual(n,h,k,p,H)
    a,c = branches(n,h,k)
    assert max(a,c)*d==1
    examples = {}
    for name,tau in [('quadratic',None),('huber',a)]:
        if tau is not None and 1-k*h <= 0:
            continue
        pts = trajectory(n,h,k,tau)
        examples[name] = dict(tau=None if tau is None else encode(tau),
             triples=[list(map(encode,t)) for t in pts],
             gram_factor=[encode(Q(1))]+[encode(t[2]) for t in pts])
    obj = dict(n=n,h=encode(h),kappa=encode(k),p_aux=encode(p),H_aux=encode(H),
             root=root.encoding() if root else None,d=encode(d),
             multipliers=[[i,j,encode(w)] for (i,j),w in sorted(lam.items())],
             squares=[[encode(c),list(map(encode,row))] for c,row in sq],
             examples=examples)
    path.write_text(json.dumps(obj,indent=2)+'\n')
    stats = replay(path)
    print(path.stem, 'OK', stats, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=Path('results/certificates'))
    parser.add_argument('--extended',action='store_true')
    args = parser.parse_args()
    out = args.out
    out.mkdir(parents=True,exist_ok=True)
    for i,(n,k,h) in enumerate((n,k,h) for n in range(1,4)
                       for k in [Q(0),Q(1,4)] for h in [Q(6,5),Q(3,2),Q(8,5)]):
        check_examples(n,h,k)
        write_pair(out/f'grid_{i:02d}.json',n,h,k)
    for i,(n,h,k) in enumerate([(1,Q(4,3),Q(1,4)),(2,Q(4,3),Q(3,8)),
                      (2,Q(5,3),Q(2,3)),(2,Q(4,3),Q(3,4)),(3,Q(1),Q(1,3)),
                      (3,Q(3,5),Q(1,10)),(5,Q(3,2),Q(1,12)),(5,Q(7,4),Q(1,5))]):
        write_pair(out/f'extra_{i:02d}.json',n,h,k)
    for n,k in [(1,Q(0)),(3,Q(0)),(3,Q(1,4)),(5,Q(0))]:
        write_pair(out/f'switch_{n}_{k.numerator}_{k.denominator}.json',n,None,k,True)
    if args.extended:
        for n,k in [(5,Q(1,3)),(7,Q(0)),(9,Q(0))]:
            write_pair(out/f'switch_{n}_{k.numerator}_{k.denominator}.json',n,None,k,True)
    print("All files verified by direct expansion.")
    for p,r in [(Q(1),Q(9,10)),(Q(3,4),Q(7,10)),(Q(6,5),Q(9,10))]:
        for n in (1,2,3,5,7,9,13,17):
            if n==1 or r**(n-1)*(1+(1+r)*sum(p**(-j) for j in range(1,n)))>1:
                check_open_end(n,p,r)
                print("open-end polynomial identity",n,p,r,"OK")


if __name__=='__main__':
    main()
