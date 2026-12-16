"""Screen equality triples at a rank-one center using oriented incidence.
Running with --catalogue also checks the rule on each observed equality.
"""
import collections,argparse
from itertools import product,combinations
from pathlib import Path
from geo import *
def plane(a):
    return tuple(sorted(span([tr(a)>>3&7,tr(a)>>6])))
def side(a):
    u,v=plane(a),plane(tr(a))
    # L_i=im A_i on the two coordinates perpendicular to e0.
    p=[f for f in (u,v)if len(f)==4 and 1 in f]
    return ['C']*(u in p)+['R']*(v in p)+['N']*(not p)
def passes(h,trans=False):
    opts=[]
    for a in h:opts.append(side(a))
    for ori in product(*opts):
        ok=True
        for s in 'CR':
            planes=[plane(a if s=='C' else tr(a))for a,b in zip(h,ori)if b==s]
            if len(planes)>(1 if trans else 2)or len(set(planes))<len(planes):ok=False
        if ok:return True
    return False
def study(path):
    hist=Counter()
    for row in Path(path).read_text().splitlines():
        vals=list(map(int,row.split()));assert len(vals)==10
        h=vals[:3];labels=sorted(vals[3:6])
        for i,t in zip(h,vals[3:6]):
            assert t=={'C':481,'R':481,'CR':482,'N':483}[''.join(side(i))]
        out=('failed' if not passes(h)else 'blocked at 483'if 483 in labels and not passes(h,True)else 'survives')
        hist[tuple(labels),out]+=1
    for labels in sorted(set(t for t,k in hist)):
        print(labels,' '.join(f'{k} {hist[labels,k]}'for k in ('failed','blocked at 483','survives')))
    agg=Counter()
    for (key,k),v in hist.items():agg[k]+=v
    print('All',agg,flush=True)
    return agg
def mine():
    from stats import reps
    from upper import transporter,rotate
    counts=Counter();mn={}
    L=line_table();trfun={}
    for pos,v in enumerate(reps()):
        for h in range(3):
            for p,k in Counter(t[h]for t in v).items():
                if k!=2 or rk[p]!=1:continue
                s=[t for t in rotate(v,h) if t[0]!=p and min(rk[t[0]],rk[t[0]^p])>1]
                if len(s)!=3:continue
                if p not in trfun:trfun[p]=transporter(p,p,[1])
                g,j=trfun[p]
                s=[action(g,j,I,t)for t in s]
                assert passes([a for a,b,c in s])
                tags=[]
                for a,b,c in s:
                    key=''.join(side(a))
                    tags.append(key+f'{rk[b]}{rk[c]}')
                    assert key!='CR'
                    if key=='C':assert b&7==0 and tr(c)&7!=0
                    if key=='R':assert tr(c)&7==0 and b&7!=0
                x=tuple(sorted(tags));counts[x]+=1
                if x not in mn:mn[x]=[pos,h,s]
    print('seen',sum(counts.values()),len(counts))
    for x,n in sorted(counts.items()):print(x,n,mn[x])
if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser();p.add_argument('path',nargs='?',default='h3trips.txt')
    p.add_argument('--catalogue',action='store_true')
    a=p.parse_args()
    study(a.path)
    if a.catalogue:mine()
