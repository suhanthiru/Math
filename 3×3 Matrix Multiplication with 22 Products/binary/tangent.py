"""Restore a single suppressed direction to obtain W + 20 over F2.

To verify an 8 x 9 x 9 quotient record and search all lifts, pass one
flat sequence of 63 nonzero trace-order masks per line and a point.
This test admits arbitrary changes of representatives in the quotient.
"""
import sys,json,argparse
from pathlib import Path
from upper import verify,pair,target,perp,dot,tr,bits,span,basis
from crosslift import eliminator,solve,coordinates
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import collision

def affine(s,a):
    assert a in range(1,512) and len(s)==21
    assert all(1<=u<512 and 1<=v<512 and 1<=w<512 for u,v,w in s)
    assert len(verify(s,[a]))==21
    f=a&-a
    return target(f)^coordinates([pair(v,w)for u,v,w in s],sum(dot(f,u)<<j for j,(u,v,w)in enumerate(s)))

def systems(s,m):
    base=[pair(v,w)for u,v,w in s]
    for i,(u,v,w)in enumerate(s):
        columns=base+[pair(1<<j,w)for j in range(9)]+[pair(v,1<<j)for j in range(9)]
        e,n=eliminator(columns)
        ans=solve(e,m)
        if ans is None:continue
        assert coordinates(columns,ans)==m
        for t in span(n):
            q=t^ans
            assert coordinates(columns,q)==m
            yield i,q

def restorations(s,a):
    m=affine(s,a)
    for i,h in systems(s,m):
        u,v,w=s[i]
        x=u^((h>>i&1)*a)
        y=h>>21&511
        z=h>>30&511
        assert x not in (0,a) and y not in (0,v) and z not in (0,w)
        other=[(r^((h>>j&1)*a),b,c)for j,(r,b,c)in enumerate(s)if j!=i]
        full=[(x,v,w),(a,y,w),(a,v,z)]+other
        assert len(verify(full,[]))==23
        masks=[a,v,tr(w),x,y,tr(z)]+[m for r,b,c in other for m in (r,b,tr(c))]
        rows=[[t>>j&1 for j in range(9)]for t in masks]
        assert [v%2 for v in collision.tensor(rows,1)]==collision.target_mm()
        yield rows

def check(path,a,save):
    count=hits=0
    with open(path,encoding="utf-8-sig") as f:
        for n,line in enumerate(f,1):
            data=list(map(int,line.split()))
            assert len(data)==63
            s=list(zip(data[::3],data[1::3],data[2::3]))
            count+=1
            for rows in restorations(s,a):
                hits+=1
                p=Path(save+f'-{n}-{hits}.json')
                obj={"rows":rows,"point":a,"record":n,"depth1":collision.lift(rows,collision.target_mm(),1),
                     "depth_ge_2_mod4":collision.lift(rows,collision.target_mm(),2)}
                p.write_text(json.dumps(obj,indent=1)+'\n',encoding='ascii')
                print('W recovered at',p,flush=True)
    print('quotients checked',count,'W lifts',hits)
    return count,hits

def selftest():
    # Force membership in the tangent span, perturb it in an independent
    # direction and compare with a second, row/column quotient criterion.
    import random
    rng=random.Random(96354)
    for _ in range(100):
        s=[(rng.randrange(1,512),rng.randrange(1,512),rng.randrange(1,512))for j in range(21)]
        j=rng.randrange(21)
        a,b,c=s[j]
        y,z=rng.randrange(512),rng.randrange(512)
        m=pair(y,c)^pair(b,z)
        for _,v,w in s:
            if rng.randrange(2):m^=pair(v,w)
        assert j in {i for i,q in systems(s,m)}
        for t in [m,m^(1<<rng.randrange(81)),rng.randrange(1<<81)]:
            def reduce(x,p):return x^((x>>(p.bit_length()-1)&1)*p)
            def proj(y,z):return pair(reduce(y,b),reduce(z,c))
            v=0
            for i in bits(t):v^=proj(1<<(i//9),1<<(i%9))
            e,_=eliminator([proj(w,h)for _,w,h in s])
            assert (solve(e,v)is not None)==(j in {i for i,q in systems(s,t)})
    print("300 exact comparisons against the double projection test")
if __name__=='__main__':
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument('path',nargs='?')
    parser.add_argument('--point',type=int,default=273)
    parser.add_argument('--prefix',default='binary-W')
    args=parser.parse_args()
    if args.path:check(args.path,args.point,args.prefix)
    else:selftest()

