"""Incremental SAT repairs with an expanding boundary, support clauses,
and tightly localized output candidates. Heuristic for proof discovery only."""
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver
from pathlib import Path
import json,time,sys
from verify import unpack
from boxcheck import data

def dist(u,v):
    a=np.bitwise_count(u^v)
    return a[...,0]+a[...,1]
def findbad(E,v):
    out=[]
    for e in np.array_split(E,160):
        i,j,w=e.T
        out.append(e[dist(v[i],v[j])>w])
    return np.concatenate(out)
class Surgery:
    def __init__(self,name,cache='tmp/short_V7p_corner_12_48_11.npz',paper='T8',d=2):
        self.t=time.monotonic()
        f=np.load(cache)
        self.q=json.loads(Path(f'records/{paper}.json').read_text())
        self.paper=paper
        _,L,R=unpack(self.q,2)
        self.step=np.array([w for S,w in L],np.uint8)
        self.N=len(f['C'])
        self.d=d
        self.P=f['P'];self.Y=f['Y'];self.Z=np.load(f'tmp/{name}.npy')
        assert self.Z.min()>=0 and self.Z.shape==(self.N,)
        self.v=self.P[self.Z]
        self.idx=f['idx'];self.rev=f['rev']
        self.off=f['yoff'];self.ys=f['ystep']
        self.dx=f['dx'];self.dy=f['dy']
        self.C=f['C'];self.D=f['D']
        self.E=f['E'];self.bad=findbad(self.E,self.v)
        self.bits=1<<np.arange(len(L),dtype=np.int32)
        self.keys=(f['X']>0)@self.bits
        assert np.all(np.diff(self.keys)>0)
        self.nb=lru_cache(maxsize=98000)(self.nblist)
        self.short=lru_cache(maxsize=18000)(self.ball)
        self.options=lru_cache(maxsize=42000)(self.alts)
        print('open',self.N,len(self.bad),self.elapsed(),flush=True)
    def elapsed(self):return round(time.monotonic()-self.t,2)
    def nblist(self,x):
        values=self.keys[x]^self.bits
        j=np.minimum(self.N-1,self.keys.searchsorted(values))
        ok=self.keys[j]==values
        return j[ok],self.step[ok]
    def ball(self,z):
        k=self.idx[z]
        nn=self.ys[self.off[k]:self.off[k+1]]
        a=np.concatenate([self.ys[self.off[t]:self.off[t+1]] for t in nn])
        return np.unique(self.rev[a])
    def alts(self,x):
        z=self.Z[x]
        if self.C[x]<=self.D.shape[1]:O=self.D[x,:self.C[x]].copy()
        elif self.d==2:O=self.short(int(z))
        else:
            if self.d==4:
                O=np.unique(np.concatenate([self.short(int(w)) for w in self.short(int(z))]))
            else:O=np.flatnonzero(dist(self.P,self.v[x])<=self.d)
        O=O[((self.dy[O]<=self.dx[x]).all(1)) & (O!=z)]
        return O
    def run(self,limit=60,cap=6000,which=None,solver='g4',strong=True):
        s=Solver(name=solver)
        self.s=s
        free={};shell={};hints=[]
        k=0;fixed=set(np.argmin(self.dx,0).tolist())
        def fresh():
            nonlocal k
            k+=1;return k
        def get(i):
            if i in free:return free[i][1][0]
            if i not in shell:shell[i]=fresh()
            return shell[i]
        def grow(x):
            nonlocal k
            if x in free:return
            old=get(x);del shell[x]
            o=self.options(x)
            Z=np.r_[self.Z[x],o]
            nc=len(Z)
            vals=[old]+list(range(k+1,k+nc));k+=nc-1
            hints.append(old)
            free[x]=(Z,vals)
            s.add_clause(vals)
            # Prefix indicators implement at most one in linear size.
            if nc<=5:
                for i,a in enumerate(vals):
                    for b in vals[:i]:s.add_clause([-a,-b])
            else:
                last=vals[0]
                for h,u in enumerate(vals[1:],1):
                    s.add_clause([-last,-u])
                    if h==nc-1:break
                    v=fresh()
                    s.add_clause([-u,v]);s.add_clause([-last,v]);last=v
            B=self.P[Z]
            j,w=self.nb(x)
            err=dist(B[:,None,:],self.v[j][None,:,:])>w
            xx,yy=np.where(err)
            for h,f in zip(xx.tolist(),yy.tolist()):
                a=vals[h];y=int(j[f])
                b=get(y);s.add_clause([-a,-b])
            for y,r in zip(j.tolist(),w.tolist()):
                if y not in free:continue
                V,u=free[y]
                if len(u)<2 or nc<2:continue
                rel=dist(B[:,None,:],self.P[V][None,:,:])<=r
                for A,C,m in [(vals,u,rel),(u,vals,rel.T)]:
                    if not strong and len(A)>len(C):continue
                    for a,row in zip(A,m.tolist()):
                        if all(row):continue
                        s.add_clause([-a]+[b for b,ok in zip(C,row) if ok])
                    if not strong and len(A)<=len(C):break
        start=time.monotonic()
        edges=self.bad.tolist()
        if which is None:which=range(len(edges))
        mandatory=set(which)
        for i in mandatory:
            x,y,w=edges[i]
            grow(x);grow(y)
        # All original defects not yet attacked may stay on unchanged pairs only.
        orig={(min(x,y),max(x,y)) for x,y,w in edges}
        for it in range(18000):
            if it%100==0 or it<=4:print('step',it,len(free),len(shell),k,self.elapsed(),flush=True)
            if len(free)>cap or k>800000 or time.monotonic()-start>limit:break
            s.set_phases(hints);hints.clear()
            s.conf_budget(10000)
            ok=s.solve_limited(assumptions=list(shell.values()))
            if ok is None:break
            if ok:
                M=s.get_model()
                sol=self.Z.copy()
                for x,(O,vals) in free.items():
                    sol[x]=next(z for z,i in zip(O,vals) if M[i-1]>0)
                B=findbad(self.E,self.P[sol])
                assert all((min(x,y),max(x,y)) in orig for x,y,w in B.tolist())
                print('PATCH',len(self.bad),len(B),int(np.count_nonzero(sol!=self.Z)),len(free),self.elapsed(),flush=True)
                self.bad=B;self.Z=sol;self.v=self.P[sol]
                self.options.cache_clear()
                s.delete()
                return True
            core=set(s.get_core() or ())
            if not core:
                print('infeasible local domains',len(free),k,self.elapsed(),flush=True)
                break
            for x in [x for x,v in shell.items() if v in core]:grow(x)
        s.delete()
        print('unresolved',len(free),k,self.elapsed(),flush=True)
        return False
def run(name,d=2,limit=60,each=0):
    S=Surgery(name,d=d)
    path='tmp/patch_'+name+'.npy'
    if each:
        prior=len(S.bad)
        for j in range(prior)[::-1]:
            if j>=len(S.bad):continue
            if S.run(limit,which=[j]):np.save(path,S.Z)
            if not len(S.bad):break
    elif S.run(limit):np.save(path,S.Z)
    if not len(S.bad):
        from flips import save
        save(S.v,S.paper,'patched')
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
