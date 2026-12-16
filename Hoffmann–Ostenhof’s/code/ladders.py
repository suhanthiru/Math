"""Two adversarial ladder families, with small shore tables and failed-edge checks."""
import csv
from collections import Counter
from itertools import product
import json
from pathlib import Path
from flows import boundary,analyze,graph6,valid
from four_ports import types

# Ports of P are vertices 0,2,1,3 in that order (left pair, right pair).
P=[(0,4),(1,4),(0,5),(3,5),(1,6),(2,6),(5,6),(2,7),(3,7),(4,7)]
D=[(0,2),(1,2),(0,3),(1,3),(2,3)]
pins=[0,2,1,3]
def require(v,*s):
    if not v:raise ValueError(s)
def move(E,s):return [(i+s,j+s) for i,j in E]
def ladder(t,kind):
    # Black edges predicted in advance. The first eight vertices are caps.
    n=2*t+8
    E=P.copy() if kind=='petersen' else D+move(D,4)
    black=[]
    E+=[(8+2*i,9+2*i) for i in range(t)]
    groups=[(8+2*i,9+2*i) for i in range(t)]
    ends=[(0,2),(1,3)] if kind=='petersen' else [(0,1),(4,5)]
    groups.insert(0,ends[0]);groups.append(ends[1])
    for j,(a,b) in enumerate(zip(groups,groups[1:])):
        if kind=='diamond' or 0<j<t:black.extend([len(E),len(E)+1])
        E+=list(zip(a,b))
    return n,E,black

def cap_table():
    E=P+[(p,j+8) for j,p in enumerate(pins)]; I=list(range(10,14))
    tab={}
    for j in [None,*range(14)]:
        B=boundary(12,E,range(8),I,j)[1]
        tab['base' if j is None else str(j)]=B
        if j is None:
            require(set(B)=={f'{a}{a}{b}{b}' for a,b in product('123',repeat=2)},'P')
        elif j>=10:
            require(len(B)==6 and all(set(w)==set('0123') and w[j-10]=='0' for w in B),'pin')
        else:require('1122' in B,'internal',j)
        print('P',j,'types',sorted(types(B)) if j is None or j<10 else 'port hole','states',len(B))
    # P has a spanning 8-cycle and contains a 5-cycle.
    for W in [(0,4,1,6,2,7,3,5),(0,4,7,3,5)]:
        require(all((u,v) in P or (v,u) in P for u,v in zip(W,W[1:]+W[:1])),'cycle')
    # Every nonempty subset of P with fewer than four exiting edges
    # is a singleton. This uses the exterior port edges, too.
    for m in range(1,256):
        b=sum((m>>u^m>>v)&1 for u,v in E)
        require(b>=4 or m.bit_count()==1,m,b)
    return {'edges':P,'pins':pins,'states_to_witnesses':tab}

def least_rows():
    # Verify that each minimum through 22 matches the diamond construction.
    # Compare by a self-contained backtracking isomorphism test.
    def iso(n,E,H):
        def adj(edges):
            a=[set() for _ in range(n)]
            for u,v in edges:a[u].add(v);a[v].add(u)
            return a
        G,F=adj(E),adj(H)
        mat={}
        def extend():
            if len(mat)==n:return True
            u=max(set(range(n))-mat.keys(),key=lambda x:(len(G[x]&mat.keys()),-x))
            choices=set(range(n))-set(mat.values())
            for i,j in mat.items():choices=choices&F[j] if i in G[u] else choices-F[j]
            for v in sorted(choices):
                mat[u]=v
                if extend():return True
                del mat[u]
            return False
        require(extend(),'catalogue minimum is not a ladder',n)
        return [mat[i] for i in range(n)]
    reps={}
    for name in ['few_white','extra_few_white']:
        with Path(f'data/{name}.csv').open(newline='') as f:
            for r in csv.DictReader(f):
                n,H=graph6(r['graph6'])
                if not 8<=n<=22:continue
                t=(n-8)//2
                _,E,J=ladder(t,'diamond')
                perm=iso(n,E,H)
                label={tuple(sorted(e)):i for i,e in enumerate(H)}
                bad={label[tuple(sorted(perm[x] for x in E[j]))] for j in J}
                require(bad=={i for i in range(len(H)) if not int(r['mask_hex'],16)>>i&1},n)
                require(n not in reps,'duplicate')
                reps[n]={'graph6':r['graph6'],'map':perm,'black':sorted(bad)}
    require(set(reps)==set(range(8,23,2)))
    return reps

def main():
    record={'pole':cap_table(),'minimum_rows':least_rows(),'examples':[]}
    for family,t0 in [('diamond',0),('petersen',2)]:
        for t in range(t0,9):
            n,E,J=ladder(t,family)
            s=analyze(n,E)
            require(s[None] is not None and J==[i for i in range(len(E)) if s[i] is None],family,t)
            for j,x in s.items():
                if x is not None:require(valid(n,E,x,j),'invalid flow')
            print(family,t,n,'white',len(E)-len(J),'black',len(J),flush=True)
            if t in (t0,5,8):
                record['examples'].append({'family':family,'t':t,'n':n,'edges':E,'black':J,
                  'flow':{('base' if j is None else str(j)):None if x is None else ''.join(map(str,x))
                          for j,x in s.items()}})
    Path('certificates/ladders.json').write_bytes((json.dumps(record,indent=1)+'\n').encode('ascii'))
if __name__=='__main__':main()
