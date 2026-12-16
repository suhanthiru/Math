"""Standalone checker for four agents, ten goods, EFX0. Python standard library only.
No solver, discovery code, generated executable, or saved verdict is trusted.
Read the mathematics in terminal.md and the proof format in README.md first.
"""
import argparse,gzip,hashlib,json,sys,time
from itertools import product,permutations,combinations
from collections import Counter
from pathlib import Path

N=range(4)
orders=list(permutations(N))
items=[[1<<g for g in range(10) if s>>g&1] for s in range(1024)]

def need(test,why):
    if not test:raise ValueError(why)

def signature(sizes,marks):
    """Rotate the directed cycle without reversing it. Sort off-cycle roles."""
    cyc=list(zip(sizes,marks))
    p=min(cyc[k:]+cyc[:k] for k in range(len(cyc)))
    left=''.join(map(str,sorted(sizes[len(cyc):])))
    return 'T'+''.join(str(s) for s,t in p)+left+'s'+''.join(str(t) for s,t in p)+'x'*len(left)

def universe():
    # Every size choice after excluding at most two nonsingletons. The cycle
    # comes first in the labelling. Tag zero means an incoming old envy edge.
    raw=set();remain=set()
    for sizes in product(range(1,5),repeat=4):
        if sum(sizes)!=9 or sizes.count(1)>1:continue
        for n in (2,3,4):
            for tags in product(*(range(s) for s in sizes[:n])):
                if tags.count(0)>n-2:continue
                code=signature(sizes,tags)
                raw.add(code)
                # At most one labelled edge can spend the physical free item.
                # A claimant with its own single leftover can substitute it if
                # only one old item is needed from the next source.
                cost=0
                for j,r in enumerate(tags):
                    if r:
                        i=(j-1)%n
                        if tags[i]==0 or sizes[i]-tags[i]!=1 or r!=1:cost+=1
                if cost>1:remain.add(code)
    need((len(raw),len(remain))==(142,87),'cycle inventory')
    return remain

def gt(i,a,b):
    """Signed name of the proposition v_i(a)>v_i(b) in the generic setting."""
    a,b=a&~b,b&~a
    need(a!=b,'strict comparison of identical sets')
    if a<b:return -gt(i,b,a)
    if not b:return 1
    return ((i+1)<<20)|(a<<10)|b

def normalize(lits):
    q=frozenset(lits)-{-1}
    if 1 in q or any(-l in q for l in q):return None
    return q

def state(code,pivot,rule):
    need(type(code)==str and code in cases,'unknown case')
    need(type(pivot)==int and pivot in range(5),'sort index')
    need(type(rule)==int and rule in (2,7),'incomplete priority coverage')
    pos=0;x=[]
    for a in code[1:5]:
        x.append(((1<<int(a))-1)<<pos);pos+=int(a)
    f=512
    need(pos==9,'pool size')
    labels=list(map(int,code[6:].rstrip('x')))
    n=len(labels)
    facts=set()
    def add(*lits):
        c=normalize(lits)
        if c is not None:facts.add(c)

    # Priority gate 2+k selects permutation k. At least one is true.
    if rule==7:
        add(*range(2,26))
        for gate,order in enumerate(orders,2):
            i=order[0]
            for g in items[1023-x[i]]:add(-gate,gt(i,x[i],g))
    # Old EFX, the pool bound, and the specified cycle.
    for j in N:
        b=x[j]
        row=j if pivot==4 else pivot
        if j<n:
            prev=(j-1)%n
            r=labels[j]
            if r==0:
                add(gt(prev,b,x[prev]))
            else:
                row=prev
                parcel=f+sum(items[b][:r])
                add(gt(prev,parcel,x[prev]))
                add(gt(j,b,parcel))
                for i in N:
                    if i!=j:add(gt(i,x[i],b))
                    for m in range(r):
                        for sub in combinations(items[b],m):add(gt(i,x[i],f+sum(sub)))
        for g,h in combinations(items[b],2):add(gt(row,g,h))
        add(gt(j,b,f))
        for h in items[b]:
            for i in N:
                if i!=j:add(gt(i,x[i],b-h))
    # No directed old cycle. Every singleton has an incoming edge.
    # At most two distinct vertices can have incoming edges.
    def envy(i,j):return gt(i,x[j],x[i])
    for j in N:
        if len(items[x[j]])==1:add(*(envy(i,j) for i in N if i!=j))
    for k in range(2,5):
        for q in permutations(N,k):
            add(*(-envy(q[i-1],q[i]) for i in range(k)))
    for q in combinations(N,3):
        for p in product(*(set(N)-{i} for i in q)):
            add(*(-envy(i,j) for i,j in zip(p,q)))
    # Enumerate rooted old-envious trees in parent-before-child order.
    # At the root j, adding the free good needs a preferred trim outside
    # the reached set. A preferred safe pair at a reached row is impossible.
    for k in range(1,5):
        for q in permutations(N,k):
            j=q[0];b=x[j]
            for pred in product(*(q[:h] for h in range(1,k))):
                out=[-envy(i,t) for i,t in zip(pred,q[1:])]
                add(*out,*(gt(i,b+f-z,x[i]) for i in N if i not in q for z in items[b+f]))
                if len(items[b])>=2:
                    for i in q:
                        for z in items[b]:add(*out,gt(i,x[i],f+z))
    return x,facts

def menu(x,rule,owners,gate):
    """Fail a sufficient condition for this competitor to refute the case."""
    need(type(owners)==str and len(owners) in (10,11) and type(gate)==int,'menu syntax')
    p=owners[:10]
    need(set('0123')<=set(p)<=set('01234'),'four nonempty bundles')
    y=[sum(1<<g for g in range(10) if p[g]==str(i)) for i in N]
    mask=0
    if len(owners)==11:
        need(owners[10] in '123456789abcdef','projection mask')
        mask=int(owners[10],16)
    changed={i for i in N if y[i]!=x[i]}
    improve=set();c=[]
    if '4' not in p:
        need(gate==0,'gate on complete allocation')
    elif rule==2:
        need(gate==0 and changed,'Pareto competitor')
        improve=changed.copy()
    else:
        need(2<=gate<=25 and changed,'guarded competitor')
        c.append(-gate)
        improve.add(next(i for i in orders[gate-2] if i in changed))
    for i in N:
        use_old=bool(mask>>i&1)
        if use_old:
            need(i in changed,'projection on unchanged bundle')
            improve.add(i)
        if i in improve:c.append(gt(i,x[i],y[i]))
        floor=x[i] if use_old else y[i]
        for j in N:
            if i!=j:
                for h in items[y[j]]:
                    t=y[j]-h
                    if t!=floor:c.append(gt(i,t,floor))
    return normalize(c)

def ints(seq):
    need(type(seq)==list and all(type(x)==int and abs(x)>1 for x in seq),'bad literals')
    return frozenset(seq)

def arithmetic(literals,weights):
    """The weighted sum of the strict gaps on this clause is nonnegative.
    Distinct subset sums exclude equality for each literal individually.
    """
    q=ints(literals)
    need(q and type(weights)==list and len(literals)==len(weights),'arithmetic size')
    vec=[0]*40
    for lit,w in zip(literals,weights):
        name=abs(lit)
        i=(name>>20)-1
        a,b=(name>>10)&1023,name&1023
        need(i in N and 0<b<a and not (a&b) and type(w)==int and w>0,'bad arithmetic term')
        coeff=w if lit>0 else -w
        for g in items[a]:vec[10*i+g.bit_length()-1]+=coeff
        for g in items[b]:vec[10*i+g.bit_length()-1]-=coeff
    need(min(vec)>=0,'invalid arithmetic inference')
    return q

def propagate(literals,refs,clauses):
    """Under the negation of the conclusion, each cited clause must be
    unit, with the final clause entirely false. Indices are zero-based."""
    q=ints(literals)
    false=set(q)
    need(type(refs)==list and refs,'missing unit trace')
    for k,j in enumerate(refs):
        need(type(j)==int and 0<=j<len(clauses),'bad premise')
        unrefuted=clauses[j]-false
        if k==len(refs)-1:
            need(not unrefuted,'no conflict')
        else:
            need(len(unrefuted)==1,'non-unit step')
            false.add(-next(iter(unrefuted)))
    return q

cases=universe()
def leaf(d):
    need(type(d)==dict and set(d)=={'case','order','rule','lines'},'bad header')
    x,facts=state(d['case'],d['order'],d['rule'])
    need(type(d['lines'])==list,'lines')
    clauses=[];stats=Counter()
    for k,r in enumerate(d['lines']):
        try:
            need(type(r)==list and r and type(r[0])==str,'syntax')
            tag=r[0];stats[tag]+=1
            if tag=='F' and len(r)==2:
                c=ints(r[1])
                need(c in facts,'unjustified contextual assumption')
            elif tag=='M' and len(r)==3:c=menu(x,d['rule'],r[1],r[2])
            elif tag=='A' and len(r) in (2,3):c=arithmetic(r[1],r[2] if len(r)==3 else [1]*len(r[1]))
            elif tag=='R' and len(r)==3:c=propagate(r[1],r[2],clauses)
            else:raise ValueError('unknown rule')
            need(c is not None and all(-z not in c for z in c),'tautology')
            clauses.append(c)
        except (ValueError,TypeError,IndexError) as e:
            raise ValueError(f"{d['case']} invalid line {k} ({e})") from e
    need(clauses and not clauses[-1],'missing final contradiction')
    return stats

def check_file(path):
    raw=gzip.decompress(Path(path).read_bytes())
    d=json.loads(raw)
    stats=leaf(d)
    return d['case'],stats,hashlib.sha256(raw).hexdigest()
def main():
    a=argparse.ArgumentParser()
    a.add_argument('files',type=Path,nargs='*')
    a.add_argument('--directory',type=Path,default=Path(__file__).resolve().parent/'proofs')
    a.add_argument('--partial',action='store_true',help='Allow a strict subset for development')
    ps=a.parse_args()
    paths=ps.files or sorted(ps.directory.glob('*.json.gz'))
    done=set();total=Counter();t=time.perf_counter()
    for path in paths:
        key,stats,h=check_file(path)
        need(key not in done,'duplicate case')
        done.add(key);total.update(stats)
        print(key,dict(stats),h,flush=True)
    print('covered',len(done),'of',len(cases),'totals',dict(total),'seconds',round(time.perf_counter()-t,3))
    if done!=cases:
        print('INCOMPLETE',len(cases-done),'missing')
        if not ps.partial:raise SystemExit(1)
    else:print('PASS. All residual exchange cycles are excluded.')
if __name__=='__main__':main()
