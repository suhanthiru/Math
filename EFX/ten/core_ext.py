"""Can an acyclic EFX core be extended by k uniformly lower items?
Also test the stronger serial-singleton extension hypothesis.
Rows d_ij = value of old bundle j minus the incumbent value; d_ii=0.
After cycles have been cleared, d_ij<=0 whenever j<i.
"""
from fractions import Fraction
from itertools import permutations,product
from pathlib import Path
from z3 import *
import argparse,json,sys,time
def generate(n,k):
    I=range(n)
    a=[]
    for p in permutations(I):
        for q in product(I,repeat=k):
            e=tuple(tuple(g for g in range(k) if q[g]==i) for i in I)
            f=lambda i:(p[i]<i)*5+(p[i]!=i)*1+len(e[i])
            bad=sum((j>i)*bool(e[p.index(j)]) for i in I for j in I)
            a.append((bad*3+sum(f(i) for i in I)+sum(len(t)**2 for t in e),p,q,e))
    return sorted(a)
def solve(args):
    n,k=args.n,args.k
    out=Path('cores');out.mkdir(exist_ok=True)
    file=out/(f"{args.type}_{n}_{k}.json")
    I=range(n);G=range(k)
    s=SolverFor('QF_LRA')
    if args.simplex is not None:s.set('arith.solver',args.simplex)
    if args.timeout:s.set('timeout',args.timeout*1000)
    # Acyclic preference matrix and positive extras, first row sorted.
    d=[[RealVal(0) if i==j else Real(f'd{i}_{j}') for j in I] for i in I]
    v=[[Real(f'v{i}_{g}') for g in G] for i in I]
    for i in I:
        for j in range(i):s.add(d[i][j]<=-1)
        for g in G:s.add(v[i][g]>=1)
    for g in range(k-1):s.add(v[0][g]>=1+v[0][g+1])
    deck=generate(n,k)
    menu=[]
    start=time.perf_counter()
    t=lambda:round(time.perf_counter()-start,3)
    while True:
        r=s.check()
        if r!=sat:break
        m=s.model()
        def scale(row):
            from math import lcm
            q=[m.eval(z,model_completion=True).as_fraction() for z in row]
            L=lcm(*(x.denominator for x in q))
            return [int(x*L) for x in q]
        vals=[scale(d[i]+v[i]) for i in I]
        best=[]
        for w,p,q,e in deck:
            for i,row in enumerate(vals):
                own=row[p[i]]+sum(row[n+g] for g in e[i])
                if own<0:break
                for j in I:
                    if i==j or not e[j]:continue
                    gs=[row[n+g] for g in e[j]]
                    if (own<row[p[j]]+sum(gs)-min(gs) or
                       args.type=='serial' and own+max(max(row[n:]),-min(row[:n]))<sum(gs)):break
                else:continue
                break
            else:best.append((p,q,e))
            if len(best)>=args.batch:break
        if not best:break
        for p,q,e in best:
            f=[]
            for i in I:
                own=d[i][p[i]]+sum(v[i][g] for g in e[i])
                if i!=p[i]:f.append(own<=-1)
                for j in I:
                    if i==j or not e[j]:continue
                    if len(e[j])==1 and p[j]<=i:continue
                    for h in e[j]:
                        f.append(own+1<=d[i][p[j]]+sum(v[i][g] for g in e[j] if g!=h))
                    if args.type=='serial' and len(e[j])>1:
                        f.append(And(*(own+1+x<=sum(v[i][g] for g in e[j]) for x in v[i]+[-b for b in d[i]])))
            s.add(Or(f))
            menu.append([p,q])
        if len(menu)%100==0:print('progress',len(menu),t(),flush=True)
        if t()>args.seconds:r=unknown;break
    print(file,r,len(menu),t(),vals if r==sat else '',flush=True)
    if r!=unknown:
        data=dict(n=n,k=k,extension=args.type)
        if r==sat:data['witness']=vals
        else:data['menu']=menu
        file.write_text(json.dumps(data))
    return r
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('k',nargs='+',type=int)
    p.add_argument('--n',type=int,default=4)
    p.add_argument('--batch',type=int,default=4)
    p.add_argument('--type',default='bottom',choices=['bottom','serial'])
    p.add_argument('--seconds',type=int,default=100)
    p.add_argument('--timeout',type=int,default=30)
    p.add_argument('--simplex',type=int,default=2)
    args=p.parse_args()
    for k in args.k:
        args.k=k;solve(args)
