"""Necessary tests for a line of type 478 at split equality."""
from split16 import *
import json
from pathlib import Path
def xor_sum(xs):
    s=0
    for x in xs:s^=x
    return s
def graph(s):
    return tuple(tuple(p&511 or p>>9 for p in span(s)[1:]if xx(u,p&511 or p>>9)==p)for u in [1,2,3])
def reducegroup(s,code):
    gs=graph(s)
    cols=tuple((u,g,l) for u,g in enumerate(gs,1)if g for l in range(code))
    for pick in product(*[(0,)+g for u,g,l in cols]):
        pts=tuple((u,b,l)for (u,g,l),b in zip(cols,pick)if b)
        if not len(s)<=len(pts)<=len(s)+3:continue
        r={};ds=[]
        for i,(u,b,l) in enumerate(pts):
            a=xx(u,b);e=1<<i
            while a:
                j=a.bit_length()-1
                if j not in r:
                    r[j]=(a,e);break
                p,t=r[j];a^=p;e^=t
            if not a:ds.append(e)
        if len(r)!=len(s):continue
        e=rref(xor_sum(pts[i][1] for i in bits(d)if pts[i][2])for d in ds)
        if len(e)!=len(ds):continue
        y=tuple(pts[i][1]for i in range(len(pts))if any(d>>i&1 for d in ds))
        yield pts,e,rref(y),tuple(ds)
@cache
def reducechoices(s,code):
    small=set();ex=False
    for pts,e,y,_ in reducegroup(s,code):
        if not e:ex=True
        else:
            t=set(j for a in e for j in columns(a)if j)
            if len(t)==1:small.add((t.pop(),e,y))
    return ex,tuple(sorted(small))
@cache
def choices(t,v,s,mode):
    if mode==0:code=1+dot(t,v)
    else:code=2
    ex,ts=reducechoices(s,code)
    return tuple([((),())]*int(ex)+[(e,y) for j,e,y in ts if j==t])
def lists(cases=None):
    if cases is None:cases=json.loads(Path(__file__).resolve().with_name("splitsets.json").read_text(encoding="ascii"))
    return [(d,e,z,w,tuple((v,tuple(s))for v,s in l))for d,e,z,w,l in cases]
def assay(mode):
    stat=Counter();typ=Counter();best=Counter()
    for i,(d,e,z,w,l) in enumerate(lists()):
        for t in range(1,8):
            stat['inc']+=1
            a=[choices(t,v,s,mode)for v,s in l]
            if not all(a):continue
            stat['loc']+=1
            live=0
            for pick in product(*a):
                k=sum(len(p)for p,q in pick)
                if 2<=k<=3:
                    st=[x for p,q in pick for x in p]
                    if len(basis(st))!=k:continue
                    h=len(basis(x for p,q in pick for x in q));typ[(k,h)]+=1
                    if h<k+2:continue
                    live+=1;stat['options']+=1
                    best[(d,e,z,w,k)]+=1
            stat['live']+=bool(live)
    print(mode,stat,typ,best,flush=True)
if __name__=='__main__':
    for mode in (0,1):assay(mode)

