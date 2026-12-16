"""An independent finite SAT encoding and a small RUP proof.
Run with --write to publish the CNF, label dictionary and proof. With no
arguments this reconstructs all three and checks each RUP step directly.
"""
from itertools import combinations
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify_t8 import Q, REGIONS, PARTIES, WORDS, check

def problem():
    left=[s for s,n in zip(REGIONS,Q) for _ in range(n)]
    right=[s for s,n in zip(REGIONS,Q) for _ in range(-n)]
    check((len(left),len(right))==(38,50),'normal')
    def pins(columns):
        return [frozenset(i for i,S in enumerate(columns) if t in S) for t in PARTIES]
    A=pins(left);B=pins(right)
    def source(c):
        s=set()
        for a,name in zip(c,['ABDF','ABEG','ACDG','ACEF'],strict=True):
            if a=='2':s.add(name)
            if a!='0':s.add(name+'H')
        U=frozenset(i for i,r in enumerate(left) if r in s)
        check(len(U)==sum(map(int,c)),'activation')
        for i,j in combinations(range(len(left)),2):
            check(any((i in P)==(i in U) and (j in P)==(j in U) for P in A),
                  'realizable inputs')
        return U
    # O and A lie exactly 14 units apart on both sides.
    check(len(A[0])==len(B[0])==14 and not A[-1] and not B[-1],'interval')
    names=WORDS.split()
    X=list(map(source,names))
    check(all(x<=A[0] for x in X) and len(set(X))==19,'words')
    check(all(len(x^y)==len(a^b) for (x,a),(y,b) in combinations(zip(A,B),2)),'pins')
    Y=[None]
    labels=[];clauses=[]
    for x in X:
        ids=[]
        for s in combinations(sorted(B[0]),len(x)):
            y=frozenset(s)
            if all(len(y^q)<=len(x^p) for p,q in zip(A,B)):
                ids.append(len(Y));Y.append(y)
        labels.append(ids)
        clauses.append(ids)
        clauses.extend([-i,-j] for i,j in combinations(ids,2))
    # For every ordered pair, a selected value must have a selected
    # partner at the required distance. Exactly one value per word.
    for i,x in enumerate(X):
        for j,z in enumerate(X):
            if i==j:continue
            d=len(x^z)
            for u in labels[i]:
                ok=[v for v in labels[j] if len(Y[u]^Y[v])<=d]
                if len(ok)!=len(labels[j]):clauses.append([-u]+ok)
    dictionary={x:{str(i):sorted(Y[i]) for i in ids} for x,ids in zip(names,labels)}
    return clauses,len(Y)-1,dictionary

def propagate(clauses,initial):
    live=set(initial)
    check(all(-u not in live for u in live),'assumptions')
    while True:
        start=len(live)
        for c in clauses:
            if any(u in live for u in c):continue
            free=[u for u in c if -u not in live]
            if not free:return None
            if len(free)==1:live.add(free[0])
        if len(live)==start:return live

def derive(clauses,labels):
    """Branching is only a proof discovery procedure."""
    active=clauses.copy()
    sets=[list(map(int,s)) for s in labels.values()]
    def visit(path):
        live=propagate(active,path)
        if live is not None:
            choices=[[u for u in ids if -u not in live] for ids in sets if not any(u in live for u in ids)]
            check(choices,'satisfying assignment')
            for v in min(choices,key=len):
                if propagate(active,path) is None:break
                visit(path+[v])
        active.append([-v for v in path])
    visit([])
    return active[len(clauses):]

def dimacs(clauses):
    return ''.join(''.join(str(i)+' ' for i in c)+'0\n' for c in clauses).encode()
def run(write=False):
    clauses,n,labels=problem()
    proof=derive(clauses,labels)
    print('T8 SAT',n,'variables',len(clauses),'clauses',len(proof),'RUP steps',proof,flush=True)
    files={'T8.cnf':f'p cnf {n} {len(clauses)}\n'.encode()+dimacs(clauses),
           'T8.drat':dimacs(proof),'T8_labels.json':(json.dumps(labels,separators=(',',':'))+'\n').encode()}
    for name,expected in files.items():
        file=Path('certificates')/name
        if write:file.write_bytes(expected)
        check(file.read_bytes()==expected,'mismatch '+name)
    for step in proof:
        check(propagate(clauses,[-u for u in step]) is None,'not RUP')
        clauses.append(step)
    check(proof[-1]==[],'missing contradiction')
    print('RUP verified',flush=True)
if __name__=='__main__':run('--write' in sys.argv)
