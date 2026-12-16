"""Check a complete dichotomy of priority patterns on four agents."""
from pathlib import Path
import itertools,json,argparse
from check_priv import replay,load,check
from digraphs import graphs,cases,boundary,load as library
from collections import Counter
def mask(arcs):
    return sum(1<<(4*a+b) for a,b in arcs)
def relabel(arcs,pi):
    return mask([(pi[i],pi[j]) for i,j in arcs])
def catalog(directory,policy):
    yes,no=library(directory,policy)
    good,bad=boundary(cases(graphs(),yes,no))
    return [yes[g] for g in good]+[no[g] for g in bad]
def run(paths,logs,solve,timeout=0):
    reports={}
    for log in logs:
        if Path(log).exists():
            for line in Path(log).read_text().splitlines():
                d=json.loads(line)
                reports[d['digest']]=d
    y=[];n=[]
    for path in paths:
        d,h=load(path)
        if h not in reports:
            if not solve:raise ValueError(('unverified proof',path))
            rec=replay(path,timeout)
            with Path(logs[-1]).open('a') as out:print(json.dumps(rec),file=out)
            print(path,rec['answer'],rec['seconds'],flush=True)
            reports[h]=rec
        check(reports[h]['arcs']==d['arcs'] and reports[h]['policy']==d['policy'])
        result=reports[h]['answer']
        check(result==('yes' if 'menu' in d else 'no'))
        (y if result=='yes' else n).append(d['arcs'])
    return y,n
def summary(y,n):
    allpi=list(itertools.permutations(range(4)))
    yes={relabel(e,p) for e in y for p in allpi}
    no={relabel(e,p) for e in n for p in allpi}
    counts=Counter()
    classes={True:set(),False:set()}
    for bits in itertools.product([False,True],repeat=12):
        edges=[a for a,b in zip(itertools.permutations(range(4),2),bits) if b]
        x=mask(edges)
        ok=any(x&h==x for h in yes)
        fail=any(x&h==h for h in no)
        if ok==fail:raise ValueError(('overlap or gap',edges))
        counts[ok]+=1
        classes[ok].add(min(relabel(edges,p) for p in allpi))
    print('labelled yes, no',counts[True],counts[False], 'unlabelled yes, no',len(classes[True]),len(classes[False]),flush=True)
    check(len(classes[True])+len(classes[False])==218)
    return counts
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--dir',default='priv')
    p.add_argument('--logs',default='privcheck.jsonl;graphs_check.jsonl')
    p.add_argument('--policies',default='full,min')
    p.add_argument('--solve',action='store_true')
    p.add_argument('--timeout',type=int,default=0)
    a=p.parse_args()
    for policy in a.policies.split(','):
        paths=catalog(a.dir,policy)
        print(policy,len(paths),flush=True)
        y,n=run(paths,a.logs.split(';'),a.solve,a.timeout)
        summary(y,n)
