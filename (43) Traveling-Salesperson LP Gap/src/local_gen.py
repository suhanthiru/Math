"""Search for and rationalize local rounding certificates.

Only the produced tables, not any optimizer output, are used for the proof.
See check_local.py for a separate exact verifier.
"""
import os
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key]='1'
from itertools import product
from math import lcm
from collections import Counter
import json, sys, time, traceback, argparse, gzip, hashlib
from pathlib import Path
from fractions import Fraction
from functools import reduce
import numpy as np
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack
from scipy.optimize import linprog
import flint
import igraph as ig
from transfers import incident,space,state,orders


def parity_sets(E,limit=3):
    inc=incident(E)
    for f in space(E,0):
        classes=tuple(state(f,s) for s in inc)
        cnt=classes.count(3)
        if cnt<=limit: yield f,classes,cnt


def joiners(E,p,f,bound):
    # Spanning trees after contracting f on V minus p.
    # p = -1 means the unrooted central piece
    n=len(E)//2
    comps=list(range(n))
    def link(c,u,v):
        a,b=c[u],c[v]
        return [a if z==b else z for z in c]
    t=n-1-(p>=0)
    for i,(u,v) in enumerate(E):
        if u!=p and v!=p and f>>i&1 and comps[u]!=comps[v]:
            comps=link(comps,u,v)
            t-=1
    if t>bound: return []
    if not t: return [0]
    avail=[(i,u,v) for i,(u,v) in enumerate(E) if u!=p and v!=p and comps[u]!=comps[v]]
    if t==1:return [1<<i for i,u,v in avail]
    ans=[]
    def dfs(c,start,k,mask):
        for j in range(start,len(avail)-k+1):
            i,u,v=avail[j]
            if c[u]==c[v]: continue
            if k==1: ans.append(mask | 1<<i)
            else: dfs(link(c,u,v),j+1,k-1,mask | 1<<i)
    dfs(comps,0,t,0)
    return ans


def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1


def allowed(pats,covered):
    # Find an assignment of forbidden pairs not yet handled. A box is a
    # vector of three-bit masks. Discard empty parts after each split.
    if not covered: return [m&-m for m in pats]
    for B in covered:
        if all(not (s&~t) for s,t in zip(pats,B)): return None
    # Pick a coordinate occurring in the greatest number of restrictions.
    j=max(range(len(pats)),key=lambda i:sum(bool(pats[i]&~b[i]) for b in covered))
    for a in bits(pats[j]):
        q=pats.copy()
        q[j]=1<<a
        Y=allowed(q,[b for b in covered if b[j]&q[j]])
        if Y:return Y
    return None


def make_system(E,p,parities,empty,cap,fanout):
    # Coordinates: four events per vertex. For a child v with bias y_i,
    # probabilities are 1/3+2*y_i-sum(y) for event i, sum(y) for event 3.
    # Work in sixths (total weight 6, connector capacity 1).
    n=len(E)//2
    full=(1<<len(E))-1
    tags=[]; cost=[]; row=[]; col=[]; val=[]
    for f,s,cnt in parities:
        if cnt-(p>=0 and s[p]==3)>empty: continue
        A=joiners(E,p,f,cap)
        if not A: continue
        B=joiners(E,p,full^f,cap-A[0].bit_count())
        if not B:continue
        base=[4*i+j for i,j in enumerate(s)]
        if fanout and len(A)*len(B)>fanout:
            # Keep a deterministic sample; absence of a solution triggers
            # a retry with a larger set of columns.
            opts=[(A[(k*len(A))//fanout],B[(k*len(B))//fanout]) for k in range(fanout)]
        else: opts=product(A,B)
        addcost=A[0].bit_count()+B[0].bit_count()
        for a,b in opts:
            idx=len(tags)
            tags.append((f,a,b))
            cost.append(addcost)
            ids=base+[4*n+i for i in bits(a|b)]
            row.extend(ids); col.extend([idx]*len(ids)); val.extend([1]*len(ids))
    if not tags: return None
    Y=[]
    extra=0
    if empty:
        extra=n
        for i in range(n):
            if i==p:continue
            for j in range(3):
                idx=len(tags)+len(Y)
                Y.append((i,j))
                row.extend([4*i,4*i+1,4*i+2,4*i+3,6*n+i])
                col.extend([idx]*5)
                val.extend([1 if k!=j else -1 for k in range(3)]+[-1,1])
    M=coo_matrix((np.array(val,float),(row,col)),shape=(6*n+extra,len(tags)+len(Y))).tocsc()
    c=np.array(cost,dtype=float)
    if Y: c=np.concatenate((c,np.full(len(Y),2000.0)))
    return tags,M[:4*n],M[4*n:],c,Y


def exact_basis(A,b,B,answer):
    # A x = b, B x <= 1, x >= 0. Find the unique rational vector on the
    # positive basic coordinates. Try common small denominators first.
    I=np.flatnonzero(answer.x>1e-8)
    x=answer.x[I]
    T=A[:,I].toarray().astype(np.int64)
    R=B[:,I].toarray().astype(np.int64)
    w=1
    for v in x:
        q=Fraction(float(v)).limit_denominator(10**5)
        w=lcm(w,q.denominator)
        if w>10**9:break
    if w<=10**9:
        z=np.rint(w*x).astype(np.int64)
        if (z>0).all() and np.array_equal(T@z,w*b) and np.all(R@z<=w):
            return [(int(i),int(a)) for i,a in zip(I,z)]
    active=np.flatnonzero(answer.ineqlin.residual < 1e-8)
    m=np.vstack((T,R[active]))
    rhs=np.concatenate((b,np.ones(len(active),dtype=np.int64)))
    mat=flint.fmpz_mat(np.column_stack((m,rhs)).tolist())
    Z,d,r=mat.rref()
    if r!=len(I) or any(Z[i,i]!=d for i in range(r)):
        raise ArithmeticError('nonbasic rational reconstruction')
    z=[int(Z[i,r]) for i in range(r)]
    if min(z)<=0:raise ArithmeticError('degenerate basis')
    return [(int(i),v) for i,v in zip(I,z)]


def find_sol(pack,p,h,ban,prior=None):
    tags,A,B,c,Y=pack
    n=A.shape[0]//4
    rhs=np.array([2,2,2,0]*n,dtype=np.int64)
    if p>=0 and h>=0:
        rhs[4*p:4*p+4]=[1,1,1,1]
        rhs[4*p+h]=3
    bnd=(0,None)
    if Y:
        bnd=np.full((len(c),2),np.inf)
        bnd[:,0]=0
        for k,(i,j) in enumerate(Y):
            if ban[i]>>j&1: bnd[len(tags)+k,1]=0
    if prior is not None:
        c=c.copy()
        for k,(i,j) in enumerate(Y): c[len(tags)+k]*=prior[i,j]
    res=linprog(c,A_eq=A,b_eq=rhs,A_ub=B,b_ub=np.ones(B.shape[0]),
                bounds=bnd,method='highs-ds',
                options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not res.success:
        if res.status!=2: raise ArithmeticError(res.message)
        return None
    sol=exact_basis(A,rhs,B,res)
    box=[7]*n
    terms=[]
    for j,w in sol:
        if j<len(tags): terms.append([w,*tags[j]])
        else:
            v,k=Y[j-len(tags)]
            box[v]&=~(1<<k)
    return box,terms


def build(E,p,parities,stats):
    n=len(E)//2
    pats=[7]*n
    if p>=0: pats[p]=1
    covers={h:[] for h in ([-1,0,1,2] if p>=0 else [-1])}
    out={h:[] for h in covers}
    base=[(0,1,0),(0,2,2),(1,2,1),(2,2,1),(2,2,0),(3,3,4),
          (4,4,3),(4,5,8)]
    todo=list(covers)
    for mode,(k,cap,fanout) in enumerate(base):
        pack=make_system(E,p,parities,k,cap,fanout)
        if pack is None:continue
        for h in todo.copy():
            while True:
                F=allowed(pats,covers[h])
                if not F:todo.remove(h);break
                result=find_sol(pack,p,h,F)
                if not result:break
                box,terms=result
                if box in covers[h]: raise ValueError('invalid solution')
                covers[h].append(box); out[h].append(terms)
                stats[mode]+=1
                if len(covers[h])>1000: raise ValueError('cover too large')
        del pack
        if not todo:break
    if todo:raise ValueError(('unresolved',p,todo,[allowed(pats,covers[i]) for i in todo]))
    return [out[h] for h in out]


def symmetries(E):
    n=len(E)//2
    # Compute a transport from a representative to each vertex. Large
    # automorphism groups require orbits only, not group enumeration.
    g=ig.Graph(n,E)
    gens=g.automorphism_group()
    transport=[None]*n
    U=[]
    for i in range(n):
        if transport[i] is not None:continue
        U.append(i)
        transport[i]=list(range(n))
        Q=[i]
        for j in Q:
            for perm in gens:
                k=perm[j]
                if transport[k] is None:
                    Q.append(k)
                    transport[k]=[perm[z] for z in transport[j]]
    return U,[v for i,v in enumerate(transport) if i not in U]


def one(task):
    idx,E,center=task
    try:
        t0=time.perf_counter()
        stats=Counter()
        if center: U,trans=[-1],[]
        else: U,trans=symmetries(E)
        parities=list(parity_sets(E,5))
        result=[[p,build(E,p,parities,stats)] for p in U]
        item=[idx,trans,result]
        return json.dumps(item,separators=(',',':')),stats,time.perf_counter()-t0
    except Exception:
        return None,traceback.format_exc(),(idx,E)


def run(n,center,workers,start=0,end=None):
    label='center' if center else 'rooted'
    tag=f'{label}{n}' if (not start and end==None) else f'{label}{n}_{start}_{end}'
    dest=Path(f'cert/{tag}.jsonl.gz')
    problems=Path(f'.work/{tag}.errors')
    S=Counter()
    items=((j,E,center) for j,E in enumerate(orders(n)) if j>=start and (end is None or j<end))
    if workers>1:
        import multiprocessing as mp
        pool=mp.Pool(workers)
        reader=pool.imap(one,items,chunksize=1 if n<12 else 3)
    else:reader=map(one,items)
    count=0; err=0; slow=0; elapsed=time.perf_counter()
    with problems.open('w') as log, dest.open('wb') as out, gzip.GzipFile(filename='',fileobj=out,mode='wb',compresslevel=5,mtime=0) as dst:
        for line,s,t in reader:
            count+=1
            if line is None:
                print('ERROR',tag,t,s,flush=True);print(t,s,file=log,flush=True);err+=1
                if err>=10:raise RuntimeError('too many errors')
                continue
            S.update(s);slow=max(t,slow)
            dst.write((line+'\n').encode('ascii'))
            if count in (1,5,20) or count%(50 if n<=12 else 200)==0:
                print(tag,count,dict(S),'errors',err,'slow',round(slow,3),'seconds',round(time.perf_counter()-elapsed,1),flush=True)
    if workers>1: pool.close();pool.join()
    print('FINISHED',tag,count,dict(S),'errors',err,'seconds',round(time.perf_counter()-elapsed,2),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',nargs='+',type=int)
    parser.add_argument('--center',action='store_true')
    parser.add_argument('-j',type=int,default=1)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--end',type=int)
    a=parser.parse_args()
    for n in a.n:run(n,a.center,a.j,a.start,a.end)
