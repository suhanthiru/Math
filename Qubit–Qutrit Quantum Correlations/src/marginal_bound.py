"""Evaluate and attain the sharp qubit marginal bound in nats.
This CLI uses binary64. For proofs and rigorous enclosures see the four
check_qubit_* scripts. Axis order is X, Y (unmeasured), Z.
"""
import argparse, json, math
from dataclasses import dataclass, asdict
from pathlib import Path
import numpy as np
from cqc import bloch, info, proj, unit

def T(s):
    if s >= 1: return math.inf
    if s <= 0: return 1.0
    w=math.sqrt(s)
    return math.atanh(w)/w

def f(x):
    x=min(abs(x),1.)
    if x==1.: return math.log(2)
    return .5*((1+x)*math.log1p(x)+(1-x)*math.log1p(-x))

def A(u,v):
    # Subtraction identity, including equal arguments.
    if max(abs(u),abs(v))>=1.: return math.inf
    d=1.-u*v
    return T(((u-v)/d)**2)/d

@dataclass(frozen=True)
class Minimum:
    x: float
    y: float
    z: float
    gap: float
    r: float
    u: float
    v: float
    p: float
    def attain(self):
        """Return the 8 by 8 state with the original signed marginal."""
        def state(a,b):
            return bloch(math.copysign(a,self.x),self.y,math.copysign(b,self.z))
        even=proj(unit([1.,0.,1.,0.]))
        odd=proj(unit([0.,1.,0.,-1.]))
        return (self.p*np.kron(state(self.u,self.v),even)+
                (1-self.p)*np.kron(state(self.v,self.u),odd))

def minimum(x,y,z):
    x,y,z=map(float,(x,y,z))
    a,b=abs(x),abs(z)
    s=a*a+b*b
    if not s+y*y<=1.+3.e-15:
        raise ValueError("the Bloch vector must have norm at most one")
    l=a+b
    if min(a,b)==0 or s+y*y>=1. or T(s+y*y)>=A(a,b):
        return Minimum(x,y,z,0.,s,max(a,b),min(a,b),float(a>=b))
    def uv(r):
        d=math.sqrt(max(0.,2*r-l*l))
        return (l+d)/2,max((l-d)/2,0.)
    if not y and l<=1.:
        r=l*l
        u,v=l,0.
    else:
        low,high=s,min(l*l,1-y*y)
        for _ in range(60):
            r=(low+high)*.5
            if r in (low,high): break
            if T(r+y*y)<A(*uv(r)): low=r
            else: high=r
        r=(low+high)*.5
        u,v=uv(r)
    p=min(1.,max(0.,(a-v)/(u-v))) if u>v else .5
    loss=(f(math.sqrt(s+y*y))-f(a)-f(b)-
          f(math.sqrt(r+y*y))+f(u)+f(v))
    return Minimum(x,y,z,-loss,r,u,v,p)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ('x','y','z'): ap.add_argument(name,type=float)
    ap.add_argument('--out',help='optional path for the 2 x 4 density matrix in NPY format')
    args=ap.parse_args()
    res=minimum(args.x,args.y,args.z)
    state=res.attain()
    print(json.dumps(dict(**asdict(res),recomputed=info(state)),indent=2))
    if args.out: np.save(Path(args.out),state,allow_pickle=False)
