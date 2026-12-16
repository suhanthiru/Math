"""SAT experiments. Existence follows when a relaxation of all strict failures is UNSAT."""
from itertools import permutations, combinations
from functools import lru_cache
from pathlib import Path
from time import perf_counter as now
import json
from pysat.solvers import Solver
from discover import unknown,decode,I,G,bits

class Theory:
    def __init__(self,solver,prefix):
        self.prefix=prefix
        self.above=[]
        self.dom=[]
        self.solver=solver
        self.all=[{} for _ in I]
        self.refs=[None]*2
        self.n=1
        self.solver.add_clause([1])
        for p in prefix:
            a=[sum(1<<g for g in p[:p.index(h) if h in p else len(p)]) for h in G]
            self.above.append(a)
            self.dom.append(self.order(a))
    @staticmethod
    def order(above):
        @lru_cache(None)
        def reliable(a,b):
            while b:
                g=b&-b
                u=a&above[g.bit_length()-1]
                if not u:return False
                a-=u&-u
                b-=g
            return True
        return reliable
    def lit(self,i,a,b,create=True):
        # v(a) > v(b), generic subset sums
        assert a!=b
        a,b=a&~b,b&~a
        if self.dom[i](a,b): return 1
        if self.dom[i](b,a): return -1
        keys=self.all[i]
        if (a,b) in keys: return keys[a,b]
        if not create:return None
        self.n+=1
        keys[a,b]=self.n
        keys[b,a]=-self.n
        self.refs.append((i,a,b))
        return self.n
    def clause(self,seq):
        if None not in seq and 1 not in seq:
            self.solver.add_clause([t for t in seq if t!=-1])
    def monotone(self,i,a,b,w,deep=0):
        # v(a)>v(b) implies a>subset(b); after pairing x in a with y in b,
        # either x>y or a-x>b-y. Similarly replace an item by an outside good.
        lit=self.lit
        for g in bits[b]:
            y=1<<g
            self.clause([-w,lit(i,a,b-y)])
            for h in bits[a]:
                x=1<<h
                if a==x and b==y:continue
                self.clause([-w,lit(i,x,y),lit(i,a-x,b-y)])
            if deep:
                for k in bits[1023-a-b]:
                    u=1<<k
                    self.clause([-w,lit(i,u,y),lit(i,a,b-y+u,False)])
    def add_order(self):
        for i in I:
            for g,h in combinations(G,2): self.lit(i,1<<g,1<<h)
    def split(self,i,a,b,w):
        a1=a
        while a1:
            b1=b
            while b1:
                if a1!=a or b1!=b:
                    self.clause([-w,self.lit(i,a1,b1),self.lit(i,a-a1,b-b1)])
                b1=(b1-1)&b
            a1=(a1-1)&a
    def trans(self,i,k):
        goods=[a for a in range(1,1024) if a.bit_count()<=k]
        for a,b,c in combinations(goods,3):
            x=self.lit(i,a,b,False)
            y=self.lit(i,b,c,False)
            z=self.lit(i,c,a,False)
            if x and y and z:
                self.clause([x,y,z]); self.clause([-x,-y,-z])
    def binary(self,i,ls):
        # Add incompatible pairs. After canceling common goods, check if
        # the sum of the two asserted gaps is <=0 by the prefix order.
        p=self.prefix[i]
        base=sum(1<<g for g in p)
        def info(u):
            a,b,w=u
            tailmask=1023-base
            # gap on successive top-prefix indicators, then max on
            # vertices including full prefix + arbitrary tails
            return [((a&m).bit_count()-(b&m).bit_count()) for m in
                    [sum(1<<g for g in p[:t+1]) for t in range(len(p))]],a&tailmask,b&tailmask,w
        ll=list(map(info,ls))
        for j,(x,a,b,w) in enumerate(ll):
            for y,c,d,z in ll[:j]:
                if x[0]+y[0]>0 or w==-z:continue
                if x[-1]+y[-1]+(a&~d).bit_count()+(c&~b).bit_count()>0:continue
                if any(t+u>0 for t,u in zip(x,y)):continue
                self.clause([-w,-z])
    def populate(self,mode):
        self.add_order()
        if 'b' in mode:
            for i in I:
                self.binary(i,[(a,b,k) for (a,b),k in self.all[i].items()])
        if 'm' in mode:
            pos=2
            while pos<len(self.refs):
                i,a,b=self.refs[pos]
                self.monotone(i,a,b,pos)
                self.monotone(i,b,a,-pos)
                if 's' in mode:
                    self.split(i,a,b,pos);self.split(i,b,a,-pos)
                pos+=1
            if 'r' in mode:
                for i in I:
                    for (a,b),w in list(self.all[i].items()):
                        self.monotone(i,a,b,w,True)
            if 't' in mode:
                for i in I: self.trans(i,2)
        else:
            for i in I:
                for g,h,k in permutations(G,3):
                    self.clause([self.lit(i,1<<g,1<<h),self.lit(i,1<<h,1<<k),self.lit(i,1<<k,1<<g)])
    def block(self,a):
        self.clause([self.lit(i,t,b) for i,b,t in unknown(a,self.prefix)])

def bench(fname,mode,solver):
    if fname=='paired': 
        menu=json.loads(Path('../baseline/tenpaired.json').read_text())
        p=[(0,1),(0,6),(7,5),(8,4)]
    else:
        data=json.loads(Path(fname).read_text())
        p,menu=data['prefix'],data['menu']
    t=now()
    with Solver(name=solver) as s:
        th=Theory(s,p)
        for a in menu: th.block(decode(a))
        before=th.n
        th.populate(mode)
        t1=now()
        print('formula',fname,mode,len(menu),before,th.n,s.nof_clauses(),round(t1-t,3),flush=True)
        r=s.solve()
        print('result',r,round(now()-t1,3),s.accum_stats(),flush=True)
        return r
if __name__=='__main__':
    import sys
    bench(sys.argv[1],sys.argv[2],sys.argv[3] if len(sys.argv)>3 else 'cd19')
