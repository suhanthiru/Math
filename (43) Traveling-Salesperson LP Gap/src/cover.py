"""Certify graph coverage by an independent labelled count and orbit sizes.

The complete argument compares two finite sets of labelled simple graphs.
No correctness property of a graph generator or graph library is used.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from math import factorial,comb,prod
from subprocess import check_output
import argparse,json,os

@lru_cache(None)
def labelled_degrees(D):
    """D is a sorted tuple of positive prescribed degrees on fixed labels."""
    if not D:return 1
    if D[-1]>=len(D) or sum(D)%2:return 0
    # Remove one fixed vertex of maximum degree.
    d=D[-1]
    C=tuple(Counter(D[:-1]).items())
    def choose(i,remaining,A):
        if i==len(C):
            if remaining:return 0
            return labelled_degrees(tuple(sorted(t for t in A if t)))
        v,s=C[i]
        return sum(comb(s,b)*choose(i+1,remaining-b,A+(v,)*(s-b)+(v-1,)*b)
                   for b in range(min(s,remaining)+1))
    return choose(0,d,())

def degree_sequences(n,total,low=3):
    if n==0:
        if total==0:yield ()
        return
    for t in range(low,total//n+1):
        for A in degree_sequences(n-1,total-t,t):yield (t,)+A

def labelled(n,k):
    return sum(factorial(n)//prod(factorial(b) for b in Counter(D).values())*
               labelled_degrees(D) for D in degree_sequences(n,2*(n+k)))

def require(b,*args):
    if not b:raise ValueError(args)

def paths(n,k):
    stem=f'{k}_{n}'
    alt=Path('data/augmented')
    if (alt/f'{stem}.g6').exists():
        return (alt/f'{stem}.g6',alt/f'{stem}.txt',alt/f'extra_{stem}.g6',alt/f'all_{stem}.g6')
    G=Path(f'data/supports/{stem}.g6')
    F=Path(f'data/cores/{stem}.txt')
    extra=Path(f'data/supports/extra_{stem}.g6')
    return G,F,extra,Path(f'.work/all_{stem}.g6')

def row(n,k,exe,split):
    stem=f'{k}_{n}'
    G,F,extra,universe=paths(n,k)
    if split:
        check_output([exe,str(n),str(k),'-split',universe,extra])
    raw=check_output([exe,str(n),str(k),G,F,extra],text=True)
    lines=raw.splitlines(); H=lines[0].split()
    log={h:int(x) for h,x in zip(H[0:-2:2],H[1:-2:2])}
    require(log['n']==n and log['k']==k)
    orders={};den={}
    for line in lines[1:]:
        kind,v,z=line.split()
        require(kind in ['aut','den'])
        D=orders if kind=='aut' else den
        v,z=int(v),int(z)
        require(v not in D and v>0 and z>0)
        D[v]=z
    require(sum(orders.values())==log['blocks']+log['extra'])
    require(sum(den.values())==log['orbits'])
    require(all(factorial(n)%a==0 for a in orders))
    size=sum(factorial(n)//a*f for a,f in orders.items())
    expect=labelled(n,k)
    require(size==expect,n,k,size,expect)
    log.update(labelled=expect,orders=orders,den=den)
    Path('cert/sparse').mkdir(parents=True,exist_ok=True)
    Path(f'cert/sparse/{stem}.json').write_text(json.dumps(log,sort_keys=True)+'\n')
    print('OK',lines[0],'labelled',size,'den',dict(sorted(den.items())),flush=True)
    return log

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('k',nargs='+',type=int)
    p.add_argument('--split',action='store_true',help='write extras from all -d3 files in .work')
    p.add_argument('--n',nargs='+',type=int)
    p.add_argument('--exe',default='.work/cover'+('.exe' if os.name=='nt' else ''))
    args=p.parse_args()
    for k in args.k:
        logs=[row(n,k,args.exe,args.split) for n in (args.n or range(k+3,2*k+1))]
        print('TOTAL',k,{key:sum(x[key] for x in logs) for key in ['blocks','extra','active','full','orbits']},flush=True)
