"""Independent verifier for exact SAT + arithmetic certificates. Never imports discovery.
The domain may be restricted to generic valuations with distinct subset sums:
a simultaneous strict failure for a finite menu persists on an open neighborhood.
Each forced prefix comparison can be made strict while preserving its order.
All signed nonconstants in the SAT model stand for strict comparisons.
"""
import argparse, json, gzip, hashlib, time
from functools import lru_cache
from pathlib import Path
from itertools import combinations
from pysat.solvers import Solver

I=range(4)
G=range(10)
subsets=[tuple(1<<g for g in G if s&(1<<g)) for s in range(1024)]
def require(c,msg):
    if not c: raise ValueError(msg)

def read(file):
    raw=Path(file).read_bytes()
    if raw[:2]==b'\x1f\x8b':raw=gzip.decompress(raw)
    d=json.loads(raw)
    require(set(d)-{'pivot'}=={'prefix','menu','cuts','mode'},'fields')
    if 'pivot' in d:require(type(d['pivot'])==int and d['pivot'] in I,'bad pivot')
    p,m=d['prefix'],d['menu']
    require(type(p)==list and len(p)==4,'rows')
    for r in p:
        require(type(r)==list and 0<len(r)<=10 and all(type(g)==int and g in G for g in r) and len(set(r))==len(r),'prefix')
    require(type(m)==list and m and all(type(a)==str and len(a)==10 and set(a)==set('0123') for a in m),'owners')
    require(type(d['mode'])==int and d['mode'] in (0,1,3,5,7),'mode')
    require(type(d['cuts'])==list,'cuts')
    return d,hashlib.sha256(raw).hexdigest()

class Formula:
    def __init__(self,s,prefix,pivot=None):
        self.s=s
        self.keys=[{} for _ in I]
        self.variables=[None,None]
        self.s.add_clause([1])
        self.rank=[{1<<g:(p.index(g) if g in p else 10) for g in G} for p in prefix]
        targets=[r.copy() for r in self.rank]
        if pivot is not None:
            free=[g for g in G if all(g not in row for row in prefix)]
            n=len(prefix[pivot])
            for g in G:
                if g not in prefix[pivot]:
                    targets[pivot][1<<g]=n
            for j,g in enumerate(free):
                self.rank[pivot][1<<g]=targets[pivot][1<<g]=n+j
        def order(t):
            return [list(tuple(sorted(rank[x] for x in z)) for z in subsets) for rank in t]
        self.sorted=order(self.rank)
        self.targets=order(targets) if pivot is not None else self.sorted
    def dominates(self,i,a,b):
        # Cancel common labels. Remaining items of b must map injectively
        # to strictly higher ranked items in a, according to the prefix.
        u,v=self.sorted[i][a&~b],self.targets[i][b&~a]
        if len(u)<len(v):return False
        return all(x<y for x,y in zip(u,v))
    def gt(self,i,a,b,insert=True):
        a,b=a&~b,b&~a
        if a==b:raise ValueError('strict comparison to self')
        d=self.keys[i]
        z=d.get((a,b))
        if z is not None:return z
        if self.dominates(i,a,b):z=1
        elif self.dominates(i,b,a):z=-1
        elif insert:
            z=len(self.variables)
            self.variables.append((i,a,b))
        else:return None
        d[a,b]=z;d[b,a]=-z
        return z

    def add(self,*lits):
        if 1 not in lits:self.s.add_clause([z for z in lits if z!=-1])

    def owner_clause(self,string,full):
        x=[0]*4
        for g,o in enumerate(string):x[int(o)]|=1<<g
        c=[]
        for i in I:
            tests=[b-t for j,b in enumerate(x) if j!=i for t in subsets[b]]
            # Directly check the dominance of every removed target, including
            # reductions of the same target and comparisons between targets.
            if not full:
                targets=[]
                for t in tests:
                    if self.dominates(i,x[i],t) or any(self.dominates(i,z,t) for z in targets):continue
                    targets=[z for z in targets if not self.dominates(i,t,z)]+[t]
            else:targets=tests
            for t in targets:
                c.append(self.gt(i,t,x[i]))
        self.add(*c)

    def cut(self,data):
        i,terms=data
        require(type(i)==int and i in I and type(terms)==list and terms,'bad cut')
        s=[0]*10; clause=[]
        for y in terms:
            require(type(y)==list and len(y)==3 and all(type(x)==int for x in y),'bad comparison')
            coefficient,a,b=y
            require(coefficient>0 and 0<=a<1024 and 0<=b<1024 and a!=b,'mask or coefficient')
            for g in G:s[g]+=coefficient*(((a>>g)&1)-((b>>g)&1))
            clause.append(-self.gt(i,a,b))
        require(s==[0]*10,('bad arithmetic cut',data,s))
        self.add(*clause)

    def axioms(self,mode):
        if not mode:return
        gt,add=self.gt,self.add
        for i in I:
            for g,h in combinations(G,2):gt(i,1<<g,1<<h)
        k=2
        while k<len(self.variables):
            if self.variables[k] is None:
                k+=1
                continue
            i,u,v=self.variables[k]
            # Each implication is checked in both orientations.
            for a,b,w in [(u,v,k),(v,u,-k)]:
                for y in subsets[b]:
                    add(-w,gt(i,a,b-y))
                    for x in subsets[a]:
                        if a==x and b==y:continue
                        add(-w,gt(i,x,y),gt(i,a-x,b-y))
                if mode&4:
                    # Splitting the difference into two differences.
                    a1=a
                    while a1:
                        b1=b
                        while b1:
                            if a1!=a or b1!=b:add(-w,gt(i,a1,b1),gt(i,a-a1,b-b1))
                            b1=(b1-1)&b
                        a1=(a1-1)&a
            k+=1
        if mode&2:
            for k in range(2,len(self.variables)):
                if self.variables[k] is None:continue
                i,u,v=self.variables[k]
                for a,b,w in [(u,v,k),(v,u,-k)]:
                    for y in subsets[b]:
                        for t in subsets[1023^a^b]:
                            z=gt(i,a,b-y+t,False)
                            if z is not None:
                                add(-w,gt(i,t,y),z)

def proof(path,backend='m22',full=False,limit=0):
    t=time.perf_counter()
    d,digest=read(path)
    with Solver(name=backend) as s:
        f=Formula(s,d['prefix'],d.get('pivot'))
        if 'pivot' in d:
            free=[g for g in G if all(g not in row for row in d['prefix'])]
            for g,h in combinations(free,2):
                f.add(f.gt(d['pivot'],1<<g,1<<h))
        for string in d['menu']:f.owner_clause(string,full)
        for c in d['cuts']:f.cut(c)
        f.axioms(d['mode'])
        prep=time.perf_counter()-t
        count=s.nof_clauses()
        if limit:
            s.conf_budget(limit)
            r=s.solve_limited()
        else:r=s.solve()
        time_s=time.perf_counter()-t
        return dict(path=str(path),prefix=d['prefix'],digest=digest,backend=backend,full=full,
                    menu=len(d['menu']),cuts=len(d['cuts']),variables=s.nof_vars(),clauses=count,
                    answer={False:'unsat',True:'sat',None:'unknown'}[r],build=round(prep,4),
                    total=round(time_s,4),conflicts=s.accum_stats()['conflicts'])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='+')
    p.add_argument('--solver',default='m22')
    p.add_argument('--full',action='store_true')
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--log',type=Path,default=None)
    a=p.parse_args(); passed=True
    for file in a.files:
        record=proof(file,a.solver,a.full,a.limit)
        print(json.dumps(record),flush=True)
        if a.log:
            with a.log.open('a') as f:print(json.dumps(record),file=f)
        if record['answer']!='unsat':passed=False
    if not passed:raise SystemExit('verification incomplete')
