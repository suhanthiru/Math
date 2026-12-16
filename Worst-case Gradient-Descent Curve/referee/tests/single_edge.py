"""A single omitted directed interpolation inequality.

All checks are exact Fractions. For fixed free data the retained slacks are
concave in h and nonincreasing in k. Thus their corner tests apply throughout
the rectangle. The omitted slack is already negative at k=0 and affine in h
there. The rate bounds are monotone in each coordinate on this rectangle.
"""
import json
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def sub(x,y,s=1):
    return tuple(a-s*b for a,b in zip(x,y,strict=True))


def slacks(X,E,f,h,k):
    n=3
    assert len(E)==n+1 and len(f)==n+2 and f[-1]==0
    x=[X]
    for g in E[:-1]:
        x.append(sub(x[-1],g,h))
    x.append((0,0))
    e=list(E)+[(0,0)]
    def Q(i,j):
        v=sub(x[i],x[j])
        d=sub(e[i],e[j])
        a=2*(f[i]-f[j]-dot(e[j],v))
        q=a-dot(d,d)-k/(1-k)*dot(sub(v,d),sub(v,d))
        assert q==a-k*dot(v,v)-dot(sub(d,v,k),sub(d,v,k))/(1-k)
        return q
    return x,[[Q(i,j) for j in range(5)] for i in range(5)]


def factors(h,k):
    p=1-k*h
    assert 0<p<=1 and h>1
    a=p**3/(p**3+h*(1+p+p*p))
    assert a==1/(1+h*(1/p+1/p**2+1/p**3))
    if k:
        assert a==k/(k-1+p**(-3))
    return a,(h-1)**3


def audit(X,E,f,H,K,step=None):
    X=tuple(X)
    E=list(map(tuple,E))
    lo,hi=H
    left,right=K
    assert 0<=left<=right<1 and 1<lo<=hi<2/(1+right)
    P,_=factors(lo,left)
    _,r=factors(hi,right)
    cap=max(P,r)
    # h increases, k increases -> p decreases, hence P decreases.
    # The other branch increases with h, independently of k.
    m=dot(E[-1],E[-1])-cap**2*dot(X,X)
    assert m>0
    signs={}
    for h in {lo,hi}:
        _,c=slacks(X,E,f,h,right)
        _,s=slacks(X,E,f,h,F(0))
        positives=[c[i][j] for i in range(5) for j in range(5) if i!=j and (i,j)!=(3,1)]
        assert len(positives)==19 and min(positives)>0 and c[3][1]<=s[3][1]<0
        assert all(c[i][i]==s[i][i]==0 for i in range(5))
        signs[str(h)]=dict(min_retained=str(min(positives)),omitted_at_zero=str(s[3][1]),
                           omitted_at_upper_k=str(c[3][1]))
        for k in {left,right}:
            _,c=slacks(X,E,f,h,k)
            assert all((c[i][j]<0)==((i,j)==(3,1)) for i in range(5) for j in range(5))
    p_l,r_l=factors(hi,left)
    p_u,r_u=factors(lo,right)
    worst_negative=min(F(z["omitted_at_upper_k"]) for z in signs.values())
    record=dict(start=X,gradients=E,values=f,h=list(map(str,H)),k=list(map(str,K)),
                switches_at_each_h=p_l>r_l and p_u<r_u,rate_cap=str(cap),
                terminal_norm_squared=dot(E[-1],E[-1]),initial_norm_squared=dot(X,X),
                squared_excess_at_least=str(m),dual_floor=str(m/(-worst_negative*cap**2)),
                endpoints=signs)
    if step:
        x,c=slacks(X,E,f,step,right)
        assert step==F(3,2) and right==F(5,39)
        assert [tuple(int(2*t) for t in v) for v in x]==[(306,-214),(240,-37),(123,-70),(60,-10),(0,0)]
        table=[[0,2723,55,604,767652],[4627,0,254,515,473711],[3455,1750,0,51,237551],
               [153740,-141605,867,0,48],[7956,23,775,592,0]]
        assert [[136*t for t in row] for row in c]==table
        assert factors(step,left)[0]==F(2060602,16479727)
        assert factors(step,right)[0]==F(18522,148236)
        assert m*16479727**2==1986448419673
        assert dot(E[3],E[3])*64-dot(X,X)==22
        assert c[3][1]+c[1][3]<0
        record["matrix_times_136"]=table
    return record


def main():
    p=ArgumentParser()
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    h=F(3,2)
    k=(F(16,125),F(5,39))
    z=((153,-107),[(22,-59),(39,11),(21,-20),(17,-16)],[6236,3109,1431,294,0])
    fixed=audit(*z,(h,h),k,step=h)
    eps=F(1,2**18)
    box=audit(*z,(h-eps,h+eps),k)
    assert fixed["switches_at_each_h"] and box["switches_at_each_h"]
    assert all(F(row["min_retained"])>F(1,6) for row in box["endpoints"].values())
    assert F(box["rate_cap"])==factors(h-eps,k[0])[0]
    assert F(fixed["endpoints"][str(h)]["omitted_at_zero"])==-120
    initial=audit((213,-31),[(53,-50),(34,32),(32,-10),(26,-8)],[8264,4139,1928,401,0],
                  (h,h),(F(1,8),)*2)
    convex=audit((149,-2),[(39,-44),(8,36),(25,-9),(25,-8)],[4112,2408,1444,345,0],
                 (F(39,25),)*2,(F(0),)*2)
    out=dict(interval=fixed,rectangle=box,initial=initial,convex=convex)
    for name,r in out.items():
        print(name,r["squared_excess_at_least"],r["dual_floor"],r["endpoints"])
    if a.out:
        a.out.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
