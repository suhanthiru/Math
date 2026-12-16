"""Seek a witness requiring the complementary switch in the cyclic layers."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'code'))
from inverse import powers, inverse, mul, partitions, involutions, cycles, direct
from odd_layers import dihedral
from math import gcd
from itertools import product

def girth(x,a,n=18):
    steps=[x,inverse(x),a]
    u=bytes(range(len(x)))
    q=[u];levels={u:(0,-1)};best=n+1
    for z in q:
        l,k=levels[z]
        if 2*l+1>=best:break
        for i,s in enumerate(steps):
            if k==i:continue
            t=mul(z,s)
            if t in levels:
                best=min(best,l+1+levels[t][0])
            else:
                levels[t]=(l+1,(1,0,2)[i]);q.append(t)
    return best

def strips(x,a,b,c):
    one=bytes(range(len(x)))
    p=powers(x)
    v=[mul(mul(u,a),inverse(u)) for u in p]
    l,r=v[-b],v[(1+c)%len(v)]
    j,k=v[0],v[1]
    H=dihedral(j,k);K=dihedral(l,r)
    R=powers(mul(l,r));S=H&K
    if not S<=set(R):return None
    t=R[(len(R)//len(S))%len(R)]
    C=dihedral(j,mul(mul(t,k),inverse(t)))
    return dict(order_H=len(H),order_K=len(K),intersection=len(S),
                success=t in C,first=next(i+1 for i,g in enumerate(R[1:]+R[:1]) if g in S),
                overlap=len(dihedral(l,k)&dihedral(j,r)),order_turn=len(C))

def attempt(q,t,b,p):
    # Pad with a fixed odd dihedral component to force group intersections.
    identity=bytes(range(q))
    x=direct([cycles(p),t,cycles(q)])
    a=direct([bytes((-i)%p for i in range(p)),b,identity])
    if gcd(q,p)>1:return
    if not len(powers(x))==q*p:return
    v=strips(x,a,1,1)
    if not v or v['overlap']<2 or v['intersection']<3 or not v['success']:return
    w=girth(x,a)
    if w<14:return
    print('found',q,list(t),list(b),p,w,v,flush=True)
    return x,a

if __name__=='__main__':
    for n in range(7,13):
        found=False
        for s in partitions(n):
            t=cycles(*s);q=len(powers(t))
            if q<7 or q%2==0:continue
            print('testing',s,flush=True)
            for b in involutions(n):
                for p in [3,5,7,11,13,17]:
                    if attempt(q,t,b,p):
                        found=True;break
                if found:break
            if found:break
        if found:break
