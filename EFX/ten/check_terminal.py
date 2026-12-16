"""Replay a terminal-state certificate independently of its generator.
All numerical tests in the SAT instance have their usual strict orientation.
The separate graph facts used below are proved in terminal.md.
"""
import json,time,hashlib,gzip,argparse
from pathlib import Path
from itertools import permutations,combinations,product
from check_sat import I,G,subsets,require,Formula,Solver

def read_terminal(file):
    raw=Path(file).read_bytes()
    if raw[:2]==b'\x1f\x8b':raw=gzip.decompress(raw)
    d=json.loads(raw)
    require(set(d)-{'tags'}=={'base','order','rule','menu','cuts','mode'},'fields')
    x,menu=d['base'],d['menu']
    require(type(x)==list and len(x)==4 and all(type(m)==int and 0<m<1024 for m in x),'base')
    require(all((u&v)==0 for u,v in combinations(x,2)) and sum(x).bit_count() in (8,9),'partial allocation')
    require(type(d['order'])==int and d['order'] in range(5),'sort')
    require(type(d['rule'])==int and d['rule'] in range(8),'objective')
    tags=d.setdefault('tags',[-1]*4)
    require(type(tags)==list and len(tags)==4 and all(type(z)==int and -1<=z<u.bit_count() for z,u in zip(tags,x)),'cycle tags')
    n=sum(t>=0 for t in tags)
    if n:require(all(t>=0 for t in tags[:n]) and sum(x).bit_count()==9 and sum(t>0 for t in tags)>=2,'cycle shape')
    require(type(d['mode'])==int and d['mode'] in (0,1,3,5,7),'mode')
    require(type(d['cuts'])==list,'cuts')
    require(type(menu)==list and all(type(a)==str and (len(a)==10 or len(a)==11 and a[-1] in '123456789abcdef') and set('0123')<=set(a[:10])<=set('01234') for a in menu),'menu')
    return d,hashlib.sha256(raw).hexdigest()

def rooted(s):
    """All outward rooted trees on an arbitrary subset containing s."""
    stack=[(frozenset({s}),frozenset())]
    seen=set()
    while stack:
        reached,arcs=stack.pop()
        if arcs in seen:continue
        seen.add(arcs)
        yield reached,arcs
        for u in reached:
            for v in set(I)-reached:
                stack.append((reached|{v},arcs|{(u,v)}))

def facts(f,x,order,tags,rule):
    lt=f.gt; add=f.add
    pool=1023^sum(x)
    n=sum(t>=0 for t in tags)
    for j,b in enumerate(x+[pool]):
        row=order if order<4 else min(3,j)
        if j<n:
            actor=(j-1)%n
            if tags[j]==0:
                add(lt(actor,b,x[actor]))
            else:
                row=actor
                T=pool|sum(subsets[b][:tags[j]])
                add(lt(actor,T,x[actor]))
                add(lt(j,b,T))
                for i in I:
                    if i!=j:add(lt(i,x[i],b))
                    for size in range(tags[j]):
                        for z in combinations(subsets[b],size):add(lt(i,x[i],pool|sum(z)))
        for a,z in combinations(subsets[b],2):add(lt(row,a,z))
    for i in I:
        add(lt(i,x[i],pool))
        for j in I:
            if i!=j:
                for g in subsets[x[j]]:add(lt(i,x[i],x[j]^g))
    if rule<2:
        for g in subsets[1023^x[0]]:add(lt(0,x[0],g))
    if rule==7:
        # Enumerate all 24 priorities with independent activation gates.
        f.orders={order:len(f.variables)+i for i,order in enumerate(permutations(I))}
        f.variables.extend([None]*24)
        add(*f.orders.values())
        for order,gate in f.orders.items():
            i=order[0]
            for g in subsets[1023^x[i]]:add(-gate,lt(i,x[i],g))
    E={(i,j):lt(i,x[j],x[i]) for i in I for j in I if i!=j}
    for k in range(2,5):
        for cyc in permutations(I,k):
            if min(cyc)==cyc[0]:add(*(-E[a,b] for a,b in zip(cyc,cyc[1:]+cyc[:1])))
    for j in I:
        if x[j].bit_count()==1:add(*(E[i,j] for i in I if i!=j))
        for reached,arcs in rooted(j):
            avoid=[-E[p] for p in sorted(arcs)]
            for g in subsets[pool]:
                # Choose any minimal preferred subset of X_j with g added.
                # A witness outside 'reached' must prefer some one-good trim.
                trims=[x[j]]+[x[j]^h^g for h in subsets[x[j]]]
                add(*avoid,*(lt(i,t,x[i]) for i in I if i not in reached for t in trims))
                if x[j].bit_count()>1:
                    # No reachable agent can improve with {old item, pool item}.
                    for i in reached:
                        for h in subsets[x[j]]:add(*avoid,lt(i,x[i],g|h))
    # At least |pool|+1 sources.
    for targets in combinations(I,4-pool.bit_count()):
        choices=[[E[i,j] for i in I if i!=j] for j in targets]
        for incoming in product(*choices):add(*(-b for b in incoming))

def challenger(f,x,rule,owners):
    floors=int(owners[10:],16) if len(owners)>10 else 0
    owners=owners[:10]
    y=[sum(1<<g for g in G if owners[g]==str(i)) for i in I]
    c=[]
    if '4' in owners and rule!=7:
        changed=[i for i in I if x[i]!=y[i]]
        require(changed,'ineffective partial challenger')
        if rule==0 or rule==1 and changed[0]==0:changed=changed[:1]
        if rule>=3 and len(changed)>1:changed=[i for i in changed if i!=rule-3]
        c.extend(f.gt(i,x[i],y[i]) for i in changed)
    for i in I:
        threshold=y[i]
        if floors&(1<<i):
            require(x[i]!=y[i],'redundant projection')
            c.append(f.gt(i,x[i],y[i]))
            threshold=x[i]
        for j in I:
            if i!=j:
                for h in subsets[y[j]]:
                    if y[j]^h!=threshold:c.append(f.gt(i,y[j]^h,threshold))
    if rule==7 and '4' in owners:
        require(x!=y,'ineffective partial challenger')
        for order,gate in f.orders.items():
            i=next(i for i in order if x[i]!=y[i])
            f.add(-gate,f.gt(i,x[i],y[i]),*c)
    else:f.add(*c)
def proof(path,backend='m22',limit=0):
    t=time.perf_counter()
    d,h=read_terminal(path);x=d['base']
    with Solver(name=backend) as s:
        f=Formula(s,[[] for _ in I])
        facts(f,x,d['order'],d['tags'],d['rule'])
        for string in d['menu']:challenger(f,x,d['rule'],string)
        for cut in d['cuts']:f.cut(cut)
        f.axioms(d['mode'])
        prep=time.perf_counter()-t
        count=s.nof_clauses()
        if limit:
            s.conf_budget(limit)
            r=s.solve_limited()
        else:r=s.solve()
        return dict(path=str(path),shape=''.join(str(u.bit_count()) for u in x),base=x,tags=d['tags'],rule=d['rule'],
                    digest=h,backend=backend,menu=len(d['menu']),cuts=len(d['cuts']),variables=s.nof_vars(),clauses=count,
                    answer={False:'unsat',True:'sat',None:'unknown'}[r],build=round(prep,4),
                    total=round(time.perf_counter()-t,4),conflicts=s.accum_stats()['conflicts'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('files',nargs='+')
    p.add_argument('--solver',default='m22')
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--log',type=Path,default=Path('checkedT.jsonl'))
    args=p.parse_args();passed=True
    for file in args.files:
        record=proof(file,args.solver,args.limit)
        print(json.dumps(record),flush=True)
        with args.log.open('a') as out:print(json.dumps(record),file=out)
        if record['answer']!='unsat':passed=False
    if not passed:raise SystemExit('verification incomplete')
