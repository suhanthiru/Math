"""Experimental top-prefix search. Run from ten/. No verdict here is a certificate."""
import argparse, json, os, sys, subprocess, time
from functools import lru_cache
from pathlib import Path
from math import lcm
from itertools import combinations, permutations
from regions import pairs

I=range(4)
G=range(10)
bits=[[g for g in G if (1<<g)&s] for s in range(1024)]
def encode(a):
    return ''.join(str(next(i for i in I if g in bits[a[i]])) for g in G)
def decode(string):
    return tuple(sum(1<<k for k,v in enumerate(string) if int(v)==i) for i in I)

def unknown(x,prefix):
    # Keep only maximal trimmed targets which our own bundle need not dominate.
    for i in I:
        rank=[10]*10
        for j,g in enumerate(prefix[i]): rank[g]=j
        def dom(a,b):
            return a.bit_count()>=b.bit_count() and all(
                u<v for u,v in zip(sorted(rank[g] for g in bits[a]), sorted(rank[g] for g in bits[b])))
        ts=[]
        for j,b in enumerate(x):
            if i==j: continue
            low=max((rank[g] for g in bits[b]), default=-1)
            for g in bits[b]:
                if rank[g]==low and not dom(x[i],b^(1<<g)):
                    ts.append(b^(1<<g))
        for t in ts:
            if not any(not u&t and dom(u,t) for u in ts):
                yield (i,x[i],t)

class Oracle:
    def __init__(self,pre,policy):
        args=[''.join(map(str,p)) for p in pre]
        self.p=subprocess.Popen([str(Path('oracle.exe' if os.name=='nt' else 'oracle').resolve()),*args,str(policy)],
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def hits(self,v,n):
        if max(map(max,v))>10**17 or min(map(min,v))<0: raise ValueError("model size")
        print(n,*(g for r in v for g in r),file=self.p.stdin,flush=True)
        data=list(map(int,self.p.stdout.readline().split()))
        if not data or len(data)%4: raise ValueError(('No allocation returned',v))
        return [tuple(data[t:t+4]) for t in range(0,len(data),4)]
    def close(self):
        self.p.stdin.close()
        self.p.wait()

class Solver:
    def __init__(self,prefix,args):
        import z3
        self.z=z3
        self.prefix=prefix
        self.args=args
        self.x=[[z3.Real(f'x{i}_{g}') for g in G] for i in I]
        self.s=s=z3.SolverFor('QF_LRA')
        if args.simplex: s.set('arith.solver',args.simplex)
        s.set(random_seed=args.seed,timeout=args.ms)
        if args.core: s.set(unsat_core=True)
        self.c={}
        for row,p in zip(self.x,prefix):
            for y in row: s.add(y>=0)
            for j,g in enumerate(p):
                if j+1<len(p): s.add(row[g]>=row[p[j+1]])
                else:
                    for h in G:
                        if h not in p: s.add(row[g]>=row[h])
    def val(self,i,b):
        key=(i,b)
        if key not in self.c:
            self.c[key]=self.z.Sum([self.x[i][g] for g in bits[b]])
        return self.c[key]
    def block(self,a,terms):
        f=self.z.Or([self.val(i,t)>=1+self.val(i,b) for i,b,t in terms])
        if self.args.core:
            self.s.assert_and_track(f,'p'+encode(a))
        else: self.s.add(f)
    def core(self):
        return [str(g)[1:] for g in self.s.unsat_core()]
    def query(self):
        ans=self.s.check()
        if ans!=self.z.sat: return str(ans)
        m=self.s.model()
        out=[]
        for r in self.x:
            x=[m.eval(y).as_fraction() for y in r]; den=lcm(*(z.denominator for z in x))
            out.append([int(z*den) for z in x])
        return out

def run(code,args):
    prefix=pairs(code) if ',' not in code else [tuple(map(int,r)) for r in code.split(',')]
    t=time.perf_counter()
    def wall():return time.perf_counter()-t
    oracle=Oracle(prefix,args.policy)
    s=Solver(prefix,args)
    result=Path(args.out)/(code+'.json')
    seen={}
    used=set()
    stat='budget'
    try:
        for step in range(args.rounds):
            if wall()>args.seconds: break
            t0=wall()
            v=s.query()
            if args.verbose and (not step%10 or wall()-t0>1):
                print(code,step,len(seen),round(wall(),3),round(wall()-t0,3),v if args.verbose>1 else '',flush=True)
            if type(v)==str:
                stat=v
                if stat=='unsat':
                    alloc=s.core() if args.core else list(seen)
                    result.write_text(json.dumps(dict(prefix=prefix,menu=alloc))+'\n')
                break
            hits=oracle.hits(v,args.batch*args.extra)
            choices=[]
            for a in hits:
                terms=frozenset(unknown(a,prefix))
                if any(q<=terms for q in choices):continue
                if terms in used: raise ValueError('earlier clause failed')
                s.block(a,terms)
                used.add(terms)
                seen[encode(a)]=terms
                choices.append(terms)
                if len(choices)>=args.batch: break
    finally:
        oracle.close()
    print(code,stat,step,len(seen),len(alloc) if stat=='unsat' else 0, round(wall(),3),flush=True)
    if stat!='unsat' and args.keep:
        result.with_suffix('.trial').write_text(json.dumps(dict(prefix=prefix,menu=list(seen)))+'\n')
    return stat

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("codes",nargs="+")
    p.add_argument("--out",default="raw")
    p.add_argument("--batch",type=int,default=4)
    p.add_argument("--extra",type=int,default=2)
    p.add_argument("--core",action="store_true")
    p.add_argument("--keep",action="store_true")
    p.add_argument("--rounds",type=int,default=300)
    p.add_argument("--seconds",type=int,default=60)
    p.add_argument("--ms",type=int,default=4000)
    p.add_argument("--simplex",type=int,default=2)
    p.add_argument("--seed",type=int,default=17)
    p.add_argument("--policy",type=int,default=1)
    p.add_argument("-v","--verbose",action="count",default=0)
    args=p.parse_args()
    Path(args.out).mkdir(exist_ok=True,parents=True)
    for code in args.codes:
        run(code,args)
