"""Independent verification for six-good residual priorities.
Positive claims use full disjunctions in cvc5. Negative claims are checked on
all 4^6 assignments, including allocations with empty bundles. No discovery imports.
"""
import argparse,itertools,hashlib,json,time
from pathlib import Path
import cvc5 as cv
from cvc5 import Kind as K
I=range(4); G=range(6)
def check(b,msg='invalid data'):
    if not b:raise ValueError(msg)
def load(path):
    data=path.read_bytes()
    d=json.loads(data)
    check(isinstance(d,dict) and set(d) in ({'policy','arcs','pivot','witness'},{'policy','arcs','pivot','menu'}))
    check(d['policy'] in ['min','full'])
    check(d['pivot'] is None or type(d['pivot'])==int and d['pivot'] in I)
    check(isinstance(d['arcs'],list))
    for pair in d['arcs']:
        check(type(pair)==list and len(pair)==2 and all(type(i)==int and i in I for i in pair) and pair[0]!=pair[1])
    check(sorted(set(map(tuple,d['arcs'])))==list(map(tuple,d['arcs'])))
    return d,hashlib.sha256(data).hexdigest()
def direct(v,arcs,policy):
    check(type(v)==list and len(v)==4 and all(type(r)==list and len(r)==6 and all(type(x)==int and x>=0 for x in r) for r in v))
    for owners in itertools.product(I,repeat=6):
        for i in I:
            vals=[sum(v[i][g] for g in G if owners[g]==j) for j in I]
            if any(vals[j]-v[i][g]+(min(v[i]) if (i,j) in arcs and policy=='min' else 0)>vals[i]
                   for g,j in enumerate(owners)):break
            if policy=='full' and any(vals[j]>vals[i] for a,j in arcs if a==i):break
        else:raise ValueError(('countermodel refuted',owners))
    return 'no'
def universal(d,arcs,timeout):
    s=cv.TermManager()
    solver=cv.Solver(s)
    solver.setLogic('QF_LRA')
    if timeout:solver.setOption('tlimit-per',str(timeout*1000))
    x=[[s.mkConst(s.getRealSort(),f'v_{i}_{g}') for g in G] for i in I]
    def plus(xs):
        if not xs:return s.mkReal(0)
        if len(xs)==1:return xs[0]
        return s.mkTerm(K.ADD,*xs)
    def gt(a,b):return s.mkTerm(K.GT,a,b)
    for i in I:
        for g in G:
            solver.assertFormula(gt(x[i][g],s.mkReal(0)))
            if i==d['pivot'] and g:solver.assertFormula(gt(x[i][g-1],x[i][g]))
    check(type(d['menu'])==list and len(d['menu']))
    for owners in d['menu']:
        check(type(owners)==str and len(owners)==6 and set(owners)==set('0123'))
        y=list(map(int,owners))
        violations=[]
        for i in I:
            def val(j,exclude=-1):return plus([x[i][g] for g in G if y[g]==j and g!=exclude])
            own=val(i)
            for g,j in enumerate(y):
                others=val(j,g)
                if d['policy']=='min' and (i,j) in arcs:
                    violations.append(s.mkTerm(K.AND,*(gt(plus([others,b]),own) for b in x[i])))
                else:violations.append(gt(others,own))
            if d['policy']=='full':
                violations.extend(gt(val(b),own) for a,b in arcs if a==i)
        solver.assertFormula(s.mkTerm(K.OR,*violations))
    r=solver.checkSat()
    if not r.isUnsat():raise ValueError(('unverified',str(r)))
    return 'yes'
def replay(path,timeout=0):
    start=time.perf_counter()
    d,h=load(path)
    arcs=set(map(tuple,d['arcs']))
    answer=direct(d['witness'],arcs,d['policy']) if 'witness' in d else universal(d,arcs,timeout)
    return dict(path=str(path),policy=d['policy'],arcs=d['arcs'],digest=h,answer=answer,
        allocations=len(d.get('menu',())) or 4096,seconds=round(time.perf_counter()-start,3))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--log',type=Path,default=Path('privcheck.jsonl'))
    p.add_argument('--timeout',type=int,default=0)
    ps=p.parse_args()
    for path in ps.files:
        r=replay(path,ps.timeout)
        print(path,r['answer'],r['allocations'],r['seconds'],flush=True)
        with ps.log.open('a') as f:print(json.dumps(r),file=f)
