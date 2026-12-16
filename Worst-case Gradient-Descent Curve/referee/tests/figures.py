"""Independent exact verification of the plotted vertices in the three TeX figures.

The inputs are the archived TikZ data. We never call a figure generator.
Coordinates printed with three decimals are treated as rounded, with an
error interval of half a unit in the last place. A drawing interpolates
between vertices, so the checks apply to vertices and labels, not all pixels.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import argparse
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def coords(text):
    return [(Q(x),Q(y)) for x,y in re.findall(r"\((\d+\.\d+),(\d+\.\d+)\)",text)]


def near(point,tx,ty):
    for printed,interval in zip(point,(tx,ty)):
        if not isinstance(interval,tuple):
            interval=(interval,interval)
        lo,hi=interval
        assert lo<=hi and max(abs(lo-printed),abs(hi-printed))<=Q(1,2000),(point,tx,ty)


def inverse(h,j=3):
    return 1+h*sum((1-h/4)**(-i) for i in range(1,j+1))


def rate(h):
    return 1/inverse(h)


def crossing():
    lo,hi=Q(1),Q(8,5)
    for _ in range(180):
        h=(lo+hi)/2
        if (h-1)**3<rate(h):
            lo=h
        else:
            hi=h
    assert (lo-1)**3<rate(lo) and (hi-1)**3>=rate(hi)
    assert 0<hi-lo<Q(1,2**180)
    return lo,hi


def curve(fig,paper):
    lo,hi=crossing()
    assert "1.43479" in paper and Q("1.434785")<lo<hi<Q("1.434795")
    plots=[coords(group) for group in re.findall(r"plot coordinates \{([^}]+)\}",fig)]
    assert len(plots)==4 and all(len(p)==101 for p in plots)
    for k,vs in enumerate(plots):
        right=k in (0,3)
        first=k in (0,2)
        for j,v in enumerate(vs):
            t=Q(j,100)
            u,w=[(1-t)*h+2*t if right else t*h for h in (lo,hi)]
            if first:
                lower,upper=rate(w),rate(u)
            else:
                lower,upper=sorted([abs(1-u)**3,abs(1-w)**3])
                if u<=1<=w:
                    lower=Q(0)
            near(v,(22+93*u,22+93*w),(16+92*lower,16+92*upper))
    assert plots[0][0]==plots[1][-1]==plots[2][-1]==plots[3][0]
    dot=coords(next(v for v in fig.splitlines() if "circle (2pt)" in v))
    assert dot==[plots[0][0]]
    trajectory=[coords(v)[0] for v in fig.splitlines() if "circle (2.0pt)" in v]
    assert len(trajectory)==4
    # The two components have initial lengths 4/5 and 3/5. The horizontal
    # formula is a product of a decreasing rate and an increasing inverse.
    for i,v in enumerate(trajectory):
        xlo=Q(4,5)*rate(hi)*inverse(lo,3-i)
        xhi=Q(4,5)*rate(lo)*inverse(hi,3-i)
        ylo,yhi=sorted([Q(3,5)*(1-h)**i for h in (lo,hi)])
        near(v,(267+106*xlo,267+106*xhi),(47+106*ylo,47+106*yhi))
    steps=[coords(v) for v in fig.splitlines() if "shorten >=" in v]
    assert steps==[trajectory[i:i+2] for i in range(3)]
    return dict(branch_vertices=sum(map(len,plots)),mixed_iterates=len(trajectory),
                switch_bounds=[str(lo),str(hi)])


def region(fig,caption):
    a=inverse(Q(4,3))
    assert a==Q(21,2)
    beta=Q(1,3)
    # At a fixed s the upper envelope uses the larger feasible z.
    smax=1/a
    split=1/(a+1/beta)
    zf=(a-1)/(2*a-1+beta*a*a)
    sf=(1-zf)/a
    grid=sorted({Q(i,120)*smax for i in range(121)}|{split,sf})
    fill,upper,lower=[coords(group) for group in
        re.findall(r"\\(?:draw|fill)\[accent[^\]]*\]\s*([^;]*);",fig)]
    assert len(upper)==len(lower)==len(grid)==123
    assert fill==lower+upper[::-1]
    for j,s in enumerate(grid):
        x=27+154*a*s
        z=min(s/beta,1-a*s)
        gap=s*s+2*s*z-beta*z*z
        near(lower[j],x,12+3400*s*s)
        near(upper[j],x,12+3400*gap)
    markers=coords("\n".join(line for line in fig.splitlines() if "circle (2pt)" in line))
    assert markers==[upper[grid.index(sf)],upper[-1]]
    for s,z,expected in [(sf,zf,("18/227","16/681","16/681")),
                         (smax,0,("2/21","4/441","2/21"))]:
        terms=(s,s*s+2*s*z-beta*z*z,s-beta*z)
        assert tuple(map(str,terms))==expected
        assert " & ".join("$"+t+"$" for t in expected) in caption
    return dict(boundary_vertices=len(upper)+len(lower),filled_vertices=len(fill),
                cap_split=str(split),table_rows=2)


def polygon(fig,caption):
    points={key:(Q(x),Q(y)) for key,x,y in re.findall(
        r"\\coordinate \(([A-Z])\) at \(\{?([-0-9/]+)\}?,\{?([-0-9/]+)\}?\);",fig)}
    r=Q(1,3)
    a=inverse(1+r,1)
    assert 1/a==r
    d=Q(4,5)*r
    w=Q(3,5)
    assert points==dict(O=(0,0),B=(d,w),C=(d,-r*w),A=(a*d,w),D=(a*d,-r*w),T=(d,0))
    assert (a*d)**2+w**2==1
    assert "d=(4/15,0)" in caption and "w=(0,3/5)" in caption
    def area(vertices):
        v=[points[z] for z in vertices]
        return abs(sum(x*Y-y*X for (x,y),(X,Y) in zip(v,v[1:]+v[:1])))/2
    assert "(O)--(B)--(C)--cycle" in fig and "(B)--(A)--(D)--(C)--cycle" in fig
    forced=area("OBC")+area("BADC")
    hull=area("OAC")
    assert forced==Q(8,15)>hull==Q(4,25)
    return dict(exact_vertices=len(points),contact_area=str(forced),triangle_area=str(hull))


def main():
    arg=argparse.ArgumentParser()
    arg.add_argument("base",type=Path)
    arg.add_argument("--out",type=Path)
    a=arg.parse_args()
    def read(name):
        return (a.base/"manuscript"/(name+".tex")).read_text(encoding="utf-8-sig")
    report=dict(curve=curve(read("curve"),read("note")),
                region=region(read("region"),read("consequences")),
                polygon=polygon(read("polygon"),read("extensions")))
    data=json.dumps(report,indent=2)+"\n"
    print(data,end="")
    if a.out:
        a.out.write_text(data,encoding="utf-8")


if __name__=="__main__":
    main()
