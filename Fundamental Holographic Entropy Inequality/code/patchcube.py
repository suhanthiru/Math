"""Relax fixed neighbors on demand, one or several holes at a time.
Search helper only, all complete witnesses go through fullcheck."""
from lazy import *
from collections import Counter
from itertools import chain
class Patch:
    def __init__(self,task,solver='g4'):
        self.a=task
        self.s=Solver(name=solver)
        self.K=1;self.s.add_clause([1])
        self.vars={}
        self.shell={}
        self.na=0;self.time=time.monotonic()
    def activate(self,x):
        a=self.a
        if x in self.vars:return
        orig=int(a.out[x]);used=self.shell.pop(x,None)
        L=np.flatnonzero(np.unpackbits(a.D[x].view('uint8'),bitorder='little')).tolist()
        assert len(L)==a.C[x]
        if orig>=0 and orig not in L:raise ValueError('label not allowed')
        if not used and orig>=0:used=self.K+1;self.K+=1
        # Prefer minimum movement from initial assignment.
        if orig>=0:
            v=a.P[orig]
            L.sort(key=lambda j:(a.P[j]^v).bit_count())
            assert L[0]==orig
        if len(L)==1:U=[1]
        else:
            U=list(range(self.K+1,self.K+1+len(L)))
            self.K+=len(L)
            if used:U[0]=used
            self.s.add_clause(U)
            enc=CardEnc.atmost(U,1,top_id=self.K,encoding=EncType.seqcounter)
            self.K=enc.nv;self.s.append_formula(enc.clauses)
        self.vars[x]=(L,U)
        P=a.P
        D=[P[z] for z in L]
        for i,d in enumerate(a.w):
            y=x^(1<<i)
            k=int(a.out[y])
            if y in self.vars:
                J,V=self.vars[y]
                # one direction suffices
                W=[P[z] for z in J]
                if len(W)<len(D):D1,U1,W1,V1=W,V,D,U
                else:D1,U1,W1,V1=D,U,W,V
                for t,u in zip(D1,U1):
                    js=[v for z,v in zip(W1,V1) if (t^z).bit_count()<=d]
                    if len(js)!=len(V1):self.s.add_clause([-u]+js)
            elif k>=0:
                fixed=(a.C[y]==1)
                p=P[k]
                wrong=[u for t,u in zip(D,U) if (t^p).bit_count()>d]
                if not wrong:continue
                if fixed:guard=1
                else:
                    if y not in self.shell:self.K+=1;self.shell[y]=self.K
                    guard=self.shell[y]
                self.s.append_formula([[-u,-guard] for u in wrong])
        if used:self.s.set_phases([used])
    def tryit(self,holes,limit=150,seconds=5,verbose=False):
        for x in holes:self.activate(x)
        n=0
        while len(self.vars)<=limit and time.monotonic()-self.time<seconds:
            n+=1
            self.s.conf_budget(25000)
            ok=self.s.solve_limited(assumptions=list(self.shell.values()))
            if ok is None:return 'timeout',len(self.vars),n
            if ok:
                model=self.s.get_model()
                dif=0
                for x,(L,U) in self.vars.items():
                    z=next(z for z,u in zip(L,U) if model[u-1]==u)
                    dif+=int(self.a.out[x]!=z)
                    self.a.out[x]=z
                return 'ok',len(self.vars),dif
            core=set(self.s.get_core() or [])
            if not core:raise RuntimeError('unconditional conflict on '+str(len(self.vars)))
            extra=[x for x,u in self.shell.items() if u in core]
            if verbose:print(n,len(self.vars),'shell',len(self.shell),'add',len(extra),'seconds',round(time.monotonic()-self.time,2),flush=True)
            if not extra:raise ValueError
            if len(extra)+len(self.vars)>limit:break
            for x in extra:self.activate(x)
        return 'cap',len(self.vars),n
    def __del__(self):self.s.delete()

def attempt(file='greed_0',tag='patch1',limit=60,seconds=2,duration=420,seed=3):
    a=Lazy()
    a.out=np.load('tmp/'+file+'.npy')
    a.w=a.width.tolist()
    t=time.monotonic()
    H=np.flatnonzero(a.out<0)
    rng=np.random.default_rng(seed)
    rng.shuffle(H)
    print('start',len(H),flush=True)
    state=Counter()
    for i,x in enumerate(H.tolist()):
        if a.out[x]>=0:continue
        p=Patch(a)
        ok,n,dif=p.tryit([x],limit,seconds)
        state[ok]+=1
        del p
        elapsed=time.monotonic()-t
        if i<5 or i%10==0:
            print(i,x,ok,n,dif,state,round(elapsed,2),flush=True)
            np.save(f'tmp/{tag}.npy',a.out)
        if elapsed>duration:break
    print('done',state,'left',int((a.out<0).sum()),'sec',round(time.monotonic()-t,3),flush=True)
    np.save(f'tmp/{tag}.npy',a.out)
    if (a.out>=0).all():a.save()
if __name__=='__main__':attempt(*sys.argv[1:3],*map(int,sys.argv[3:]))
