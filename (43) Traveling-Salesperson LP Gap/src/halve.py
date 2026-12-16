"""Exact construction with three mandatory crossings and one thin edge.
All row weights in this generator have total mass 3+epsilon. See the
independent integer tests in check_halve.py.
"""
import json,gzip,io
from collections import Counter
from pathlib import Path
from itertools import combinations
from math import lcm
from fractions import Fraction as Q

# Code format: parity state, destination, aA bB ab ac bc AB.
# Each input port is used exactly as originally assigned, with a split
# port moved as a whole to a vertex in the replacement.
def amplify(t,e):
    return {'00110111':2*t,'00220022':1-e-2*t,
            '10121010':2*t,'11210012':2*t,'20110011':2+2*e-4*t}

def close(e):
    p='00110111 10121010 11211100'.split()
    q='00110111 00111021 10121010 10210011 11211100 11120101 20111101'.split()
    return {r:(1-9*e)*(r in p)+4*e*(r in q) for r in sorted(set(p+q))}

def seed(k,e):
    info=json.loads(Path(f'cert/seed{k}.json').read_text())
    n=info['n'];d=info['d']
    E=[(u,v,Q(z,d)) for u,v,z in info['edges']]
    p=info['vertex'];H=info['star']
    W=Counter()
    coef=e/Q(info['endpoints'][1]['eps'])
    if coef<0 or coef>1:raise ValueError('outside interpolation interval')
    for f,record in zip((1-coef,coef),info['endpoints']):
        for w,s in record['rows']:W[tuple(map(int,s))]+=f*Q(w,record['scale'])
    cuts=[]
    for mask in range(1,1<<(n-1)):
        U={i for i in range(n) if mask>>i&1}
        if sum(z for a,b,z in E if (a in U)!=(b in U))==2:cuts.append(U)
    return E,p,H,n,W,cuts

def replace(data,e,final):
    E,p,H,n,W,cuts=data
    U,D,T=H;t=E[T][2]
    if final:
        if t!=e:raise ValueError('terminal value')
        D,T=T,D
    def other(q):
        x,y,z=E[q]
        if p not in (x,y):raise ValueError('port')
        return x^y^p
    a,b,c,A,B=p,n,n+1,n+2,n+3
    S={a,b,c,A,B}
    cuts=[Z|S if p in Z else Z for Z in cuts]+[S]
    keep=[j for j in range(len(E)) if j not in H]
    d=E[T][2]/2
    F=[E[j] for j in keep]+[(c,other(U),Q(1)),(a,other(D),1-2*d),
        (A,other(T),d),(B,other(T),d),(a,A,Q(1)),(b,B,Q(1)),
        (a,b,d),(a,c,d),(b,c,1-d),(A,B,1-d)]
    backlog=[[] for _ in range(4)]
    for r,w in (close(e) if final else amplify(t,e)).items():
        z,v,*I=map(int,r)
        if w<0:raise ValueError('mixture')
        if w:backlog[z].append([w,v,tuple(I)])
    R=Counter()
    for row,mass in W.items():
        if not mass:continue
        h=row[U];i=row[D];j=row[T]
        queue=backlog[2*(i%2)+j%2]
        X=tuple(row[l] for l in keep)+(h,i)
        while mass:
            w,v,I=queue[-1]
            r=min(mass,w)
            if j==2:
                R[X+(j,0)+I]+=r/2
                R[X+(0,j)+I]+=r/2
            else:R[X+((0,j) if v else (j,0))+I]+=r
            mass-=r
            queue[-1][0]-=r
            if not queue[-1][0]:queue.pop()
    if any(backlog):raise ValueError('unmatched')
    if final:return F,[a,b,c],None,n+4,R,cuts
    return F,A,[len(keep)+i for i in (4,9,2)],n+4,R,cuts

def instance(k,r):
    info=json.loads(Path(f'cert/seed{k}.json').read_text())
    e=Q(1,info['d']*2**r)
    data=seed(k,e)
    for _ in range(r):data=replace(data,e,False)
    F,S,_,n,R,cuts=replace(data,e,True)
    d=lcm(*(w.denominator for a,b,w in F))
    b=lcm(*(z.denominator for z in R.values()))
    return dict(seed=k,halvings=r,n=n,k=len(F)-n,epsilon=str(e),beta=str(4/(3+e)),
                shore=S,D=d,edges=[[min(a,v),max(a,v),int(w*d)] for a,v,w in F],
                scale=b,law=[[int(z*b),''.join(map(str,row))] for row,z in R.items() if z],
                tight=[sorted(C) for C in cuts])

def split(example,h):
    # Metric quotient is a theta with h edges per arm, plus a uniform
    # perturbation. Each old city maps to one of its two endpoints.
    n=example['n']
    S=set(example['shore'])
    D=example['D']
    E=[];arms=[];m=n
    images=[[0 if i in S else h,0] for i in range(n)]
    for a,b,w in example['edges']:
        if (a in S)==(b in S) or w<D:
            E.append([a,b,w])
            continue
        if a not in S:a,b=b,a
        chain=[a]+list(range(m,m+h-1))+[b];m+=h-1
        images.extend([[r,len(arms)] for r in range(1,h)])
        arms.append(chain)
        E.extend([u,v,D] for u,v in zip(chain,chain[1:]))
    # Feasible LP optimum. Use zero-length subdivisions for any extra
    # cities at the right terminal, before perturbing.
    L=[]
    for left,right in combinations(arms,2):
        L.extend([[left[j],right[j],1] for j in (0,-1)])
    for j,P in enumerate(arms):
        if j==0:
            P=P[:-1]+sorted(set(range(n))-S-{p[-1] for p in arms})+P[-1:]
        L.extend([a,b,2] for a,b in zip(P,P[1:]))
    # Traverse two arms fully. Double all but the last edge of the third.
    # Keep one visit to each position, expanding the two endpoint classes.
    tour=sorted(S)+arms[2][1:-1]+arms[0][1:-1]+sorted(set(range(n))-S)+arms[1][-2:0:-1]
    e=Q(example['epsilon'])
    return dict(n=m,h=h,core=example['n'],D=D,x=E,k=example['k'],images=images,
                metric='theta graph distances of images plus eta off the diagonal',
                eta=str(Q(1,8*m)),optimum_twice=L,tour=tour,
                lp=str(3*h+Q(1,8)),C=str(4*h-2+Q(1,8)),cx=str((3+e)*h+Q(1,8)))

def output(name,values):
    with open('cert/'+name+'.jsonl.gz','wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as g:
        for row in values:g.write((json.dumps(row,separators=(',',':'))+'\n').encode('ascii'))

if __name__=='__main__':
    cases=[(5,2),(5,4),(7,3),(8,2),(8,3),(8,7),(8,32),(8,100)]
    if Path('cert/seed9.json').exists():cases+=[(9,2)]
    examples=[instance(k,r) for k,r in cases]
    output('thin',examples)
    output('thin_metric',[split(instance(8,2),512)])
    for ex in examples:print('HALVE',ex['seed'],ex['halvings'],ex['n'],ex['k'],ex['epsilon'],ex['beta'],len(ex['law']))
