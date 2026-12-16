"""Adaptive search at fixed centered data. Exploratory only.
Each cut is a graph entropy vector. Test prospective quotient vertices first
against the forced median closure, then against projections using all forced
pairs. Exact cut models supply additional rows for later iterations.
"""
from centrefibre import subgroup,normalize,library,orbits
from complete_center import sb,centered
from projgraph import witness as projected_graph
from treecuts import witness as badtree
from projection import *
from starfibre import tight_rank
from rank import flowcut
from collections import Counter
from scipy.optimize import LinearConstraint,Bounds,milp
from scipy.sparse import csr_matrix

def center(stars=1,T=(1,1,1,1),match=0):
    n=7
    edges=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
    c={m:0 for m in masks(n)}
    for i,u in enumerate(T):
        m=sum(2<<j for j,e in enumerate(edges) if i in e)
        c[1+m]=stars
        c[127-m]=-u
    c[127]=-stars
    for k in range(0,6,2):
        values=[sum(T[i] for i in range(4) if i not in edges[h])-stars for h in (k,k+1)]
        g=max(max(values),match)
        c[1+(6<<k)]=g
        for h in range(2):c[1+(2<<(k+h))]=values[h]-g
    c[1]=-sum(c.values())
    q=list(c.values())
    assert not (np.array(q)@M(7)).any()
    return q

def side(sym='I'):
    # A superbalanced non-A summand is specified by the coefficients
    # of the terms of size >=3. Eliminate singletons and pairs.
    n=7;s=masks(n);perms=list(subgroup(sym))
    ix={m:j for j,m in enumerate(s)}
    classes=sorted({tuple(sorted({int(p[i]) for p in perms})) for i,m in enumerate(s)
                 if m.bit_count()>=3 and not m&1})
    A=np.zeros((len(classes),len(s)),np.int32)
    for j,C in enumerate(classes):
        for i in C:
            A[j,i]=1
            h=[z for z in range(n) if s[i]>>z&1]
            for a,b in it.combinations(h,2):A[j,ix[(1<<a)+(1<<b)]]-=1
            for a in h:A[j,a]+=len(h)-2
    D=M(7)
    for a,b in it.combinations(range(8),2):assert not (A@(D[:,a]^D[:,b])).any()
    return A

def inputs():
    S,U=library()
    U0=np.vstack([S,U])
    row=[U0]
    for p in Path('tmp').glob('*negative.json'):
        z=json.loads(p.read_text())['entropy']
        if len(z)==127:row.append(np.array([z]))
    for p in Path('tmp').glob('tetra_add*.npy'):
        row.append(np.load(p))
    H=np.vstack(row).astype(np.int32)
    return H

def simplex(v,S0=None):
    # Limited estimate from tree and graph contacts.
    r=fast(v,4500)
    if not r[0]:return None
    return tight_rank(v,r)

class Finder:
    def __init__(self,name):
        self.name=name;self.seed=inputs()
        self.plus=Path('tmp/tetra_add'+name+'.npy')
        self.file=Path('tmp/tetra_find'+name+'.jsonl')
        self.perms=list(orbits(7))
        self.time=time.monotonic()
        self.rows=[];self.checks=0
        self.done=set()
        self.results={}
        self.rng=np.random.default_rng(sum(map(ord,name))+317)
        self.R=[]
        self.group=None
        for p in Path('tmp').glob('tetra_find*.jsonl'):
            for s in p.read_text().splitlines():self.done.add(tuple(json.loads(s)['q']))
    def finish(self):
        if self.rows:np.save(self.plus,np.stack(self.rows))
    def add(self,q,ent):
        row=np.asarray(ent,np.int32)
        assert row@np.asarray(q,np.int32)<0
        d=self.traces
        for u in self.perms:
            v=row[u].copy()
            t=v.tobytes()
            if t not in d:
                self.rows.append(v);d.add(t)
    def run(self,centered,sym,steps,tag='',maxweight=130,secs=920,integer=0):
        t1=time.monotonic()
        rng=self.rng;A=side(sym)
        if not len(A):return
        v=np.asarray(sb(centered),np.int32)
        C=np.vstack((self.seed,np.stack(self.rows))) if self.rows else self.seed
        self.traces=set(x.tobytes() for x in C)
        # Many cuts differ only by a positive multiple in this 42-space.
        # Deduplicate for the evolving LP. Keep all variable-dependent tests.
        T=np.column_stack([v,A.T]).astype(np.int64)
        P=C.astype(np.int64)@T
        U=np.gcd.reduce(P,axis=1);P=P[U>0]//U[U>0,None]
        P=np.unique(P,axis=0)
        if ((P[:,0]<0)&(np.abs(P[:,1:]).sum(1)==0)).any():
            print('projection fails a graph test',tag,sym,flush=True)
            return
        P=P[np.abs(P[:,1:]).sum(1)>0]
        B=P[:,1:].copy();h=-P[:,0].copy()
        W=len(B)
        take=np.zeros(W,bool)
        sigma=np.abs(B).sum(1)
        take[sigma<=np.partition(sigma,min(1200,W-1))[min(1200,W-1)]]=True
        low=np.flatnonzero(h>=0)
        take[low[:300]]=True
        take[rng.integers(W,size=200)]=True
        print('start',tag,sym,'dim',len(A),'rows',W,'active',int(take.sum()),'s',round(time.monotonic()-self.time,2),flush=True)
        plus=len(self.rows)
        e=np.eye(127);F=np.block([[A.T,-e],[-A.T,-e]]);E=np.r_[-v,v]
        position=0;extra=[];track=Counter()
        # Uniformly nonnegative on all known cone tests. Terms with low
        # activity receive occasional extra penalties for small-support trials.
        center_cost=B.astype(float).mean(0)
        for trial in range(steps):
            if time.monotonic()-t1>secs:break
            w=trial%10
            num=2**int(rng.integers(0,6))
            target=B[rng.integers(W,size=num)].T@rng.random(num)/num
            reg=rng.random(127)
            if w==0:target*=0;reg[:]=1
            if w in (1,2):reg.fill(0)
            if w in (3,4):reg=reg**4*.05
            if w in (5,6):reg=reg**6
            if w==7:reg=reg**10*10
            if w==8:target=center_cost;reg=reg**4
            if w==9:target=target*4;reg=reg**2
            if trial>0:target+=center_cost*(.1+4*rng.random())
            K=np.r_[target,reg]
            for it0 in range(95):
                if time.monotonic()-t1>secs:break
                if len(self.rows)>plus:
                    Y=np.stack(self.rows[plus:]).astype(np.int64)@T
                    plus=len(self.rows)
                    extra.extend(Y.tolist())
                mat=np.column_stack([-h[take],B[take]])
                if extra:mat=np.vstack([mat,np.asarray(extra)])
                M=np.vstack([np.pad(-mat[:,1:],((0,0),(0,127))),F])
                b=np.r_[mat[:,0],E]
                if integer:
                    r=milp(K,integrality=np.r_[np.ones(len(A)),np.zeros(127)],bounds=Bounds(np.r_[np.full(len(A),-8),np.zeros(127)],np.r_[np.full(len(A),8),np.full(127,80)]),
                        constraints=LinearConstraint(csr_matrix(M),-np.inf,b),options=dict(threads=1,time_limit=4))
                else:
                    r=linprog(K,csr_matrix(M),b,bounds=[(-8,8)]*len(A)+[(0,None)]*127,method='highs',options={'threads':1,'time_limit':5})
                if r.x is None:track['LP'+str(r.status)]+=1;break
                z=r.x[:len(A)]
                bad=B@z-h;ids=np.flatnonzero(bad<-1e-6)
                if len(ids):
                    take[ids[np.argsort(bad[ids])[:55]]]=1;continue
                q=normalize(z@A+v)
                if q is None:track['large']+=1;break
                key=min(tuple(np.array(q,dtype=object)[p]) for p in self.perms)
                if key in self.done:track['seen']+=1;break
                mag=sum(-t for t in q if t<0)
                if max(sum(t*s>0 for t in q) for s in (1,-1))>64:track['large']+=1;break
                rc=fast(q,cap=4500)
                if rc[0] is False:
                    _,s=badtree(q,rc)
                    self.add(q,s)
                    track['tree']+=1
                    continue
                if rc[0] is None:track['cap']+=1;break
                P0=profile(q)
                # Start with A. Then test small intervals with additional
                # forced data in a few different orientations.
                order=[(7,0)]+[(a,b) for a,b in it.combinations(range(8),2) if (a,b)!=(0,7)]
                passed=0;neg=False
                for p0,p1 in order:
                    l,r,c,ax=condition(q,p0,p1,P0)
                    if not l or not r:continue
                    cost=size(l,False)*len(r)
                    if cost>2100 and (p0,p1)!=(7,0):continue
                    if (p0,p1)!=(7,0) and mag>maxweight:continue
                    g=projected_graph(q,p0,p1,P0,limit=2)
                    if g:
                        self.add(q,g[1]);track['graph']+=1;neg=True;break
                    if g is None:passed+=1
                if neg:continue
                self.done.add(key)
                if mag>maxweight:track['large']+=1;break
                t=round(time.monotonic()-self.time,2)
                stat=tight_rank(q,rc)
                row=dict(q=q,tag=tag,sym=sym,k=-q[-1],cost=mag,npass=passed,score=[int(i) for i in stat])
                with self.file.open('a') as out:print(json.dumps(row),file=out)
                print('new',tag,sym,trial,-q[-1],row['score'],'passed',passed,'s',t,flush=True)
                track['new']+=1;break
            if trial%10==0:
                print('step',tag,sym,trial,'active',int(take.sum()),'extra',len(self.rows),track,'s',round(time.monotonic()-self.time,2),flush=True)
                if self.rows:self.finish()
        self.finish()
        print('done',tag,sym,len(self.rows),track,'s',round(time.monotonic()-self.time,2),flush=True)

if __name__=='__main__':
    import sys
    U=Finder(sys.argv[1])
    for kind in sys.argv[3:]:
        for val in kind.split(','):
            tags,sym=val.split('-')
            integer=tags.startswith('i')
            tags=tags.lstrip('i')
            c=center(1,tuple(map(int,tags)))
            U.run(c,sym,int(sys.argv[2]),tags,integer=int(integer))
