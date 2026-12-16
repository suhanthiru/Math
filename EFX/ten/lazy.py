"""Theory separation by one exact linear solve per active row, for benchmarking."""
from bool_proof import *
import z3
from collections import Counter
class Check:
    def __init__(self,p):
        self.s=z3.SolverFor('QF_LRA')
        self.s.set('arith.solver',2)
        y=[z3.Real('x'+str(g)) for g in G]
        self.y=y
        self.s.add(*(x>=1 for x in y))
        for k,g in enumerate(p):
            self.s.add(*(y[g]>=y[h]+1 for h in G if h not in p[:k+1]))
        self.terms={};self.c={};self.lits={};self.vals={}
        self.forbid={}
    def val(self,b):
        if b not in self.terms:self.terms[b]=z3.Sum([self.y[g] for g in bits[b]])
        return self.terms[b]
    def test(self,assume,th,num):
        # assert only signs helping at least one allocation fail
        L=[]
        for u in assume:
            if u not in self.c:
                i,a,b=th.refs[abs(u)]
                if u<0:a,b=b,a
                self.c[u]=z3.Bool(str(u))
                self.s.add(z3.Implies(self.c[u],self.val(a)>=self.val(b)+1))
                self.lits[self.c[u].get_id()]=u
            L.append(self.c[u])
        nogoods=[]
        while len(nogoods)<num and self.s.check(*L)==z3.unsat:
            core=self.s.unsat_core()
            seen={b.get_id() for b in core}
            nogoods.append([-self.lits[i] for i in seen])
            L=[v for v in L if v.get_id() not in seen]
        return nogoods

def trial(fname,mode,solver,n):
    if fname=='paired':
        menu=json.loads(Path('../baseline/tenpaired.json').read_text())
        p=[(0,1),(0,6),(7,5),(8,4)]
    else:
        data=json.loads(Path(fname).read_text())
        p,menu=data['prefix'],data['menu']
    t=now()
    with Solver(name=solver) as s:
        th=Theory(s,p)
        systems=[Check(r) for r in p]
        clauses=[]
        for a in menu:
            c=[th.lit(i,t,b) for i,b,t in unknown(decode(a),p)]
            th.clause(c)
            clauses.append(c)
        before=th.n
        th.populate(mode)
        t1=now()
        print('formula',fname,mode,len(menu),before,th.n,s.nof_clauses(),round(t1-t,3),flush=True)
        conflicts=Counter()
        for epoch in range(1000):
            r=s.solve()
            if not r:break
            m=[0]+s.get_model()
            active=[set() for i in I]
            for c in clauses:
                for w in c:
                    if m[abs(w)]==w:
                        active[th.refs[abs(w)][0]].add(w)
                        break
            changed=False
            for i in I:
                cs=systems[i].test(active[i],th,n)
                for c in cs:
                    th.clause(c)
                    conflicts[len(c)]+=1
                    changed=True
            if not changed: break
            if epoch%10==0:print('theory',epoch,round(now()-t1,3),conflicts,s.accum_stats(),flush=True)
        print('result',r,round(now()-t1,3),epoch,conflicts,s.accum_stats(),flush=True)
        return r
if __name__=='__main__':
    import sys
    trial(sys.argv[1],sys.argv[2],sys.argv[3] if len(sys.argv)>3 else 'cd19',int(sys.argv[4]) if len(sys.argv)>4 else 5)
