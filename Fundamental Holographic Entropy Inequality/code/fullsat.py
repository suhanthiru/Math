"""Finite local SAT on compact closures of defective edges. Search only."""
from nearfull import *
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from functools import lru_cache

def pair(a,b):
    return (a,b) if a<b else (b,a)

class Solver8:
    def __init__(self,a,Z):
        self.a=a;self.Z=Z;self.t=time.monotonic()
        w=failures(a,Z)
        self.bad={pair(int(i),int(j)):int(d) for i,j,d in a.E[w,:]}
        print('start',len(self.bad),a.now(),flush=True)
        self.s=np.array(a.steps,np.int32)
        self.b=1<<np.arange(len(a.L),dtype=np.int32)
        self.radius=2
        self.na=0
        self.terminal=set(np.flatnonzero(a.C==1).tolist())
    @lru_cache(maxsize=50000)
    def adj(self,x):
        a=self.a
        key=a.keys[x]^self.b
        i=np.searchsorted(a.keys,key)
        ok=a.keys[i.clip(0,a.N-1)]==key
        return i[ok],self.s[ok]
    @lru_cache(maxsize=5000)
    def ball(self,z,r):
        a=self.a
        stk=[int(a.idx[z])]
        f=set(stk)
        lim=0
        for _ in range(r):
            end=len(stk)
            for j in range(lim,end):
                i=stk[j]
                for v in a.ystep[a.yoff[i]:a.yoff[i+1]].tolist():
                    if v not in f:
                        f.add(v);stk.append(v)
            lim=end
        D=a.rev[stk]
        return D[D>=0]
    def near(self,x,r):
        a=self.a
        if a.C[x]<=a.K:return a.D[x,:a.C[x]]
        F=self.ball(int(self.Z[x]),r)
        return F[np.all(a.dy[F]<=a.dx[x],axis=1)]
    def within(self,x,y,d):
        r=np.bitwise_count(self.a.P[x,None,:]^self.a.P[y][None,:,:])
        return r[:,:,0]+r[:,:,1]<=d
    def solve(self,x0,y0,cap=65,rad=2,backend='g4',dur=4,mode=0):
        a=self.a
        start=time.monotonic()
        S=Solver(name=backend)
        free={};shell={};hints=[];top=1
        S.add_clause([1])
        target=pair(x0,y0)
        def grow(x):
            nonlocal top
            if x in free:return
            root=x in target
            v=shell.pop(x,None)
            if v is None:top+=1;v=top
            hints.append(v)
            D=self.near(x,rad if root or mode&2 else 2)
            adj,steps=self.adj(x)
            # Never introduce a new bad edge. Ignore already existing defects
            # except for the one that must be removed by this patch.
            ok=self.within(D,self.Z[adj],steps)
            A=adj.tolist();E=steps.tolist()
            for j,y in enumerate(A):
                if pair(x,y) in self.bad and pair(x,y)!=target:ok[:,j]=True
            keep=np.ones(len(D),bool)
            for j,y in enumerate(A):
                if y in self.terminal:keep&=ok[:,j]
            # Formula uses one variable per label including the current one.
            I=np.flatnonzero(keep)
            if not len(I):S.add_clause([]);return
            T=I[D[I]!=self.Z[x]]
            if not np.any(D[I]==self.Z[x]):
                S.add_clause([-v])
                ids=list(range(top+1,top+1+len(T)));top+=len(T)
                D=D[T];ok=ok[T]
            else:
                T=np.r_[np.flatnonzero(D==self.Z[x])[:1],T]
                ids=[v]+list(range(top+1,top+len(T)));top+=len(T)-1
                D=D[T];ok=ok[T]
            S.add_clause(ids)
            if len(ids)<7:
                for i,h in enumerate(ids):
                    for k in ids[:i]:S.add_clause([-k,-h])
            else:
                m=CardEnc.atmost(ids,1,top_id=top,encoding=EncType.seqcounter)
                S.append_formula(m.clauses);top=m.nv
            U=np.array(ids,np.int32)
            free[x]=(D,U)
            clauses=[]
            for j,y in enumerate(A):
                e=pair(x,y)
                if e in self.bad and e!=target:continue
                if y in free:
                    F,V=free[y]
                    q=self.within(D,F,E[j])
                    if len(F)>len(D):
                        left,right,M=U,V,q
                    else:left,right,M=V,U,q.T
                    for w,row in zip(left.tolist(),M):
                        if not row.all():clauses.append([-w]+right[row].tolist())
                    if mode&1:
                        for w,row in zip(right.tolist(),M.T):
                            if not row.all():clauses.append([-w]+left[row].tolist())
                elif not ok[:,j].all():
                    if y not in shell:top+=1;shell[y]=top
                    lit=shell[y]
                    clauses.extend([[-lit,-w] for w in U[~ok[:,j]].tolist()])
            S.append_formula(clauses)
        try:
            grow(x0);grow(y0)
            for i in range(cap+1):
                if len(free)>cap or time.monotonic()-start>dur:return None,len(free),top,'limit'
                S.set_phases(hints);hints.clear()
                S.conf_budget(3000)
                res=S.solve_limited(assumptions=list(shell.values()))
                if res is None:return None,len(free),top,'budget'
                if res:
                    l=S.get_model();changed={}
                    for x,(D,U) in free.items():
                        z=next(t for t,u in zip(D.tolist(),U.tolist()) if l[u-1]==u)
                        if z!=self.Z[x]:changed[x]=z
                    return changed,len(free),top,'success'
                core=set(S.get_core() or ())
                if not core:return None,len(free),top,'domain'
                for x in [x for x,z in shell.items() if z in core]:grow(x)
        finally:S.delete()
        return None,len(free),top,'loop'
    def update(self,patch):
        a=self.a
        for x,z in patch.items():self.Z[x]=z
        for x in patch:
            I,D=self.adj(x)
            ok=self.within(self.Z[[x]],self.Z[I],D)[0]
            for y,v in zip(I.tolist(),ok.tolist()):
                p=pair(x,y)
                assert v or p in self.bad
                if v:self.bad.pop(p,None)
    def run(self,name,cap=65,rad=2,mode=0,seconds=280,seed=853):
        q=list(self.bad)
        np.random.default_rng(seed).shuffle(q)
        ctr=Counter();start=time.monotonic();nv=0
        for j,e in enumerate(q):
            if time.monotonic()-start>seconds:break
            if e not in self.bad:continue
            changes,m,n,r=self.solve(*e,cap=cap,rad=rad,dur=min(20,max(2,cap/18)),mode=mode)
            ctr[r]+=1;nv+=n
            if changes is not None:
                self.update(changes);assert e not in self.bad
            if j<6 or j%20==19:
                print('patch',j,len(self.bad),m,n,r,dict(ctr),nv,self.a.now(),flush=True)
        np.save('tmp/'+name+'.npy',self.Z)
        print('final',dict(ctr),len(self.bad),self.a.now(),flush=True)
        assert self.a.quality(self.Z)==len(self.bad)
        if not self.bad:self.a.done(self.Z)
def run(prior='chain1',name='sat8a',*extra):
    a=Full(32)
    Z=np.load('tmp/'+prior+'.npy')
    S=Solver8(a,Z);S.run(name,*extra)
if __name__=='__main__':run(*sys.argv[1:3],*map(int,sys.argv[3:]))
