"""Search small obstructions on a tight interval. Ancillary experiment."""
import sys,json,itertools as it,random
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from encode import terms,vertices,pins,dist
from labels import costs,output_labels,sets,candidates,bits
import numpy as np

def subset(q,fold=1,full=0):
    n,L,R=terms(q)
    R1=[(s,b) for s,b in R if s&1]
    K=[j for j,(s,b) in enumerate(L) if s&1]
    if full:
        f=lambda x:tuple(x[j] for j in K)
        X=np.array(list(vertices([L[j] for j in K],'real')),int)
        tags=[''.join(map(str,x)) for x in X]
    else:
        Z=[];tags=[]
        for p in it.product((0,2),range(3),range(3),range(3)):
            if sum(p)==0:continue
            x=dict(zip(('ABDFH','ABEG','ACDG','ACEF'),p))
            for s in list(x)[1:]:
                x[s+'H']=min(1,x[s]);x[s]=max(0,x[s]-1)
            Z.append([x.get(''.join(chr(65+j) for j in range(8) if s>>j&1),0) for s,b in (L[j] for j in K)])
            tags.append(''.join(map(str,p)))
        X=np.array(Z,int)
    Y=np.array(list(vertices(R1,'unit' if fold else 'grid')),int)
    M=np.zeros((len(Y),len(R)),int); M[:,[j for j,(s,b) in enumerate(R) if s&1]]=Y
    N=np.zeros((len(X),len(L)),int);N[:,K]=X
    B=sets(n,R,M)
    C=list(candidates(n,L,N,B))
    return tags,X,Y,[[i for i in bits(z)] for z in C]

def problem(tags,X,Y,C,backend='g4'):
    s=Solver(name=backend)
    n=len(X);top=n
    labels={}
    for j,w in enumerate(C,1):
        free=list(range(top+1,top+1+len(w)));top+=len(w)
        s.add_clause([-j]+free)
        if len(w)>1:
            enc=CardEnc.atmost(free,1,top_id=top,encoding=EncType.seqcounter)
            s.append_formula(enc.clauses);top=enc.nv
        labels[j]=np.array(free)
    P=(Y[:,None,:]>np.arange(3)[None,:,None]).reshape(len(Y),-1)
    assert Y.max()<=3
    P=P@(1<<np.arange(P.shape[1],dtype=np.uint64))
    W=[P[c] for c in C]
    for a,b in it.combinations(range(n),2):
        d=np.abs(X[a]-X[b]).sum()
        if d>=np.abs(X[a]).sum()+np.abs(X[b]).sum():continue
        T=np.bitwise_count(W[a][:,None]^W[b][None,:])<=d
        if T.all():continue
        for i,j,V in [(a+1,b+1,T),(b+1,a+1,T.T)]:
            for h,row in enumerate(V):
                if not row.all():s.add_clause([-int(labels[i][h]),-j]+labels[j][row].tolist())
    return s,labels

def explore(fold=1,full=0,number=500):
    q=json.loads(Path('records/T8.json').read_text())
    tags,X,Y,C=subset(q,fold,full)
    print(len(tags),len(Y),min(map(len,C)),max(map(len,C)),sum(map(len,C)))
    s,labels=problem(tags,X,Y,C)
    pool=list(labels)
    assert not s.solve(pool)
    print('initial core',len(s.get_core()),s.nof_vars(),s.nof_clauses())
    best=999;chosen=[]
    rng=random.Random(3007)
    for j in range(number):
        rng.shuffle(pool)
        if j%3==2:
            sel=set(rng.sample(chosen,len(chosen)//2))
            pool.sort(key=lambda x:x not in sel)
        if s.solve(pool):raise ValueError()
        u=set(s.get_core())
        r=list(u);rng.shuffle(r)
        for x in r:
            if x in u and not s.solve(list(u-{x})):u=set(s.get_core())
        if len(u)<best:
            chosen=list(u);best=len(u)
            names=[tags[j-1] for j in chosen]
            print('new',j,best,names,flush=True)
            Path(f'tmp/tiny8_{fold}_{full}.json').write_text(json.dumps(names))
    print('best',best)
if __name__=='__main__':explore(*map(int,sys.argv[1:]))
