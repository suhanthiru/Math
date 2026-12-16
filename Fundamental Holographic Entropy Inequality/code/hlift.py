"""Integer refinements of the pins of a seven-party facet.
Candidate selection only. Every rejection involves a necessary graph inequality
or a projected interval test. Survivors need separate validity and rank proofs.
"""
from projgraph import profile,find,terms,size,hipvec,lv,masks
from stars import *
from fastmed import fast
from treecuts import witness,graph
from lift import fmt
from pysat.solvers import Minicard
from collections import Counter
from rank import flowcut
from math import gcd
from threading import Timer

class Search:
    def __init__(self,tag,axis,group=0):
        self.name=f'{tag}_{axis}{group}'
        self.sol=Minicard()
        self.tag=tag
        self.v=hipvec(tag.replace('p',"'"))
        n,L,R=terms(self.v)
        self.N=len(L)
        self.X=L+R
        self.s=np.array([1]*len(L)+[-1]*len(R),np.int32)
        self.weights=np.array([t for m,t in self.X],np.int32)
        self.masks=[m for m,t in self.X]
        self.u=np.array([masks(8).index(m) for m,t in self.X])
        self.w=np.array([masks(8).index(m|128) for m,t in self.X])
        self.base=np.zeros(255,np.int32)
        self.base[self.u]=self.s*self.weights
        self.B=np.stack([np.ones_like(self.s)]+[(np.array(self.masks)>>i)&1 for i in range(7)])*self.s
        self.nv=0;self.us=[];self.repeated={};self.constraints=set()
        for m,t in self.X:
            vs=list(range(self.nv+1,self.nv+t+1));self.nv+=t
            self.us.append(vs)
            for a,b in zip(vs,vs[1:]):self.sol.add_clause([a,-b])
        for r in self.B:
            self.le(r,0,False);self.le(-r,0,False)
        # 'star' chooses a triple by omitting group. 'matching' forces all three.
        stars=[j for j,(m,t) in enumerate(L) if m&1 and m.bit_count()==4]
        match=[j for j,(m,t) in enumerate(L) if m&1 and m.bit_count()==3]
        ids=[j for i,j in enumerate(stars) if i!=group] if axis=='star' else match
        assert len(ids)==3
        for j in ids:
            a,b=self.us[j];self.sol.add_clause([a]);self.sol.add_clause([-b])
        self.perms=self.symm()
        self.rows=[]
        self.tstart=time.monotonic()
        _,_,_,F,G,_=profile(self.v)
        for x,y in zip(F,G):
            gap=int(x.sum()-y.sum())
            assert gap>=0 and gap%2==0
            self.le((np.r_[x,y]>0)*self.s,gap//2)
        # Necessary H-coverage on old star pairs (half masses) and triples.
        H=tuple(m for m,a in R if m&1 and m.bit_count()==4)
        U=self.masks.index(127)
        for k in [1,2,3]:
            for T in it.combinations(stars,k):
                a=np.zeros_like(self.s);a[list(T)]=1
                a[U]=-1
                if k>=2:
                    # At a weight-three triangle, at least one of its copies
                    # can have H. The exact bound below saturates at one.
                    col=[w for w in H if k==3 or all(w|self.masks[t]!=127 for t in T)]
                    a=np.zeros_like(self.s);a[list(T)]=1;a[U]=-1
                    self.le(a-sum((np.eye(len(a),dtype=int)[self.masks.index(w)] for w in col),np.zeros_like(a)),0)
                    b=[w for w in col if self.weights[self.masks.index(w)]==3]
                    if b:
                        for w in col:
                            if w not in b:a[self.masks.index(w)]-=1
                        self.le(a,1)
                else:self.le(a,0)
        for f in Path('tmp').glob('*negative.json'):
            obj=json.loads(f.read_text());s=obj.get('entropy',[])
            if len(s)==255 and np.dot(s,self.base)>=0:self.cut(s)
        for f in Path('tmp').glob('hcuts_*.jsonl'):
            for line in f.read_text().splitlines():
                if not line:continue
                try:w=json.loads(line)
                except Exception:continue
                self.cut(w,save=False)
        W,S=starset(8,2,14)
        self.A=(S[:,self.u]-S[:,self.w])*self.s
        self.b=S@self.base
        assert self.b.min()>=0
        for i in np.flatnonzero(W.sum(1)<=6):
            self.le(self.A[i],self.b[i])
        print(self.name,'start',len(self.constraints),self.nv,len(self.perms),flush=True)
    def symm(self):
        outs=[];I=masks(8);ids={m:j for j,m in enumerate(I)}
        for p in it.permutations(range(3)):
            t=[0]+[1+i*2+j for i in p for j in [0,1]]+[7]
            P=np.array([ids[sum(1<<a for i,a in enumerate(t) if m>>i&1)] for m in I])
            if (self.base[P]==self.base).all():outs.append(P)
        return outs
    def le(self,a,b,reduce=True):
        a=np.array(a,np.int32);b=int(b)
        if reduce:
            # H balances. Add a linear combination to reduce the encoding.
            for r in self.B[:1]:
                u=sorted((r*a).tolist())[len(r)//2]
                a=a-r*u
        g=gcd(*map(int,a))
        if g:a=a//g;b=b//g
        z=(a.tobytes(),b)
        if z in self.constraints:return
        self.constraints.add(z)
        b-=int(np.minimum(a,0)@self.weights)
        if b<0:self.sol.add_clause([]);return
        if b>=int(abs(a)@self.weights):return
        l=[]
        for w,V in zip(a.tolist(),self.us):
            if w==0:continue
            for u in V:
                for i in range(abs(w)):
                    if i and (u,i) not in self.repeated:
                        self.nv+=1;self.repeated[u,i]=self.nv
                        self.sol.add_clause([-u,self.nv]);self.sol.add_clause([u,-self.nv])
                    y=u if not i else self.repeated[u,i]
                    l.append(y if w>0 else -y)
        self.sol.add_atmost(l,b)
    def cut(self,s,save=False):
        S=np.asarray(s,np.int32)
        for p in self.perms:
            t=S[p];d=t@self.base
            assert d>=0
            self.le((t[self.u]-t[self.w])*self.s,d)
        if save:
            with open(f'tmp/hcuts_{self.name}.jsonl','a') as out:print(json.dumps(S.tolist()),file=out)
    def run(self,limit=300,cap=2000,maxsurvive=8):
        report=Counter()
        for step in range(cap):
            if time.monotonic()-self.tstart>limit:break
            clock=Timer(25,self.sol.interrupt);clock.start()
            try:ok=self.sol.solve_limited(expect_interrupt=True)
            finally:clock.cancel();self.sol.clear_interrupt()
            if not ok:
                print(self.name,'relaxation',ok,'step',step,flush=True);break
            y=set(self.sol.get_model())
            z=np.array([sum(a in y for a in v) for v in self.us],np.int32)
            assert not (self.B@z).any()
            self.sol.add_clause([-a if a in y else a for V in self.us for a in V])
            slack=self.b-self.A@z
            bad=np.flatnonzero(slack<0)
            if len(bad):
                for i in bad[np.argsort(slack[bad])[:50]]:self.le(self.A[i],self.b[i])
                report['star']+=1;continue
            v=lv(self.v,z[:self.N].tolist(),z[self.N:].tolist())
            test=fast(v)
            if test[0] is False:
                t,e=witness(v,test);self.cut(e,save=True);report['tree']+=1
            else:
                if test[0]:
                    g=find(v,cap=13000,limit=3)
                    if g:
                        self.cut(g[1],save=True)
                        report['proj']+=1
                        continue
                n,l,r=terms(v)
                w=dict(tag=self.name,q=v,c=z.tolist(),closure=test[0],inputs=size(l,False),labels=size(r))
                with open(f'tmp/hlive_{self.name}.jsonl','a') as fh:print(json.dumps(w),file=fh)
                print('survivor',step,w['inputs'],w['labels'],z.tolist(),flush=True)
                report['surv']+=1
                if report['surv']>=maxsurvive:break
            if step%30==0:print(self.name,'step',step,len(self.constraints),self.nv,report,'sec',round(time.monotonic()-self.tstart,2),flush=True)
        print(self.name,report,'sec',round(time.monotonic()-self.tstart,2),flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:
        tag,i=p.split(':');i=int(i)
        w=Search(tag,'star' if i<4 else 'matching',i)
        w.run()
        w.sol.delete()
