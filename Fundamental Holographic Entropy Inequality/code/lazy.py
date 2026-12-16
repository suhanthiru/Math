"""Lazy CSP discovery on the full F7 cube.
After a failed greedy extension, expose the incident labels and constraints
to a SAT solver. Learned selections concern a proper subset, until the
entire full table passes the independent verifier.
"""
from bitsolve import *
from fullcheck import fullcheck
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
seplib=ct.CDLL(str(Path('tmp/separator.dll' if os.name=='nt' else 'tmp/separator.so').resolve()))

def prepare_job(tag='F7'):
    with np.load(f'tmp/bac_{tag}.npz') as r:return [r[k] for k in ('Y','C','D','B','width')]

class Lazy:
    def __init__(self,tag='F7',seed=0,solver='cadical195'):
        self.tag=tag
        self.v=hipvec(tag)
        self.n,self.L,self.R=terms(self.v)
        self.Y,self.C,self.D,self.B,self.width=prepare_job(tag)
        self.P=packed(self.R,self.Y)[:,0].tolist()
        self.c=self.C.copy()
        self.d=self.D.copy()
        self.order=np.argsort(self.C+np.random.default_rng(seed).random(len(self.C))).astype(np.int32)
        self.N=len(self.C)
        self.out=np.zeros(self.N,np.int32)
        self.events=np.empty((1000000,2),np.int32)
        self.solver=Solver(name=solver)
        self.nodes={}
        self.edges=set()
        self.k=1
        self.nc=0
        self.solver.add_clause([1])
        self.seed=seed
    def lits(self,x):
        if x in self.nodes:return self.nodes[x]
        c=int(self.C[x])
        labels=np.flatnonzero(np.unpackbits(self.D[x].view(np.uint8),bitorder='little')).tolist()
        assert c==len(labels)
        if c==1:V=[1]
        elif c==2:self.k+=1;V=[self.k,-self.k]
        else:
            V=list(range(self.k+1,self.k+1+c));self.k+=c
            self.solver.add_clause(V);self.nc+=1
            if c<6:
                for j,b in enumerate(V):
                    for a in V[:j]:self.solver.add_clause([-a,-b]);self.nc+=1
            else:
                enc=CardEnc.atmost(lits=V,bound=1,encoding=EncType.seqcounter,top_id=self.k)
                self.k=enc.nv;self.solver.append_formula(enc.clauses);self.nc+=len(enc.clauses)
        self.nodes[x]=labels,V
        return labels,V
    def edge(self,x,y):
        if x>y:x,y=y,x
        b=(x<<20)+y
        if b in self.edges:return
        self.edges.add(b)
        d=int(self.width[(x^y).bit_length()-1])
        assert (x^y).bit_count()==1
        I,U=self.lits(x);J,V=self.lits(y)
        if len(I)>len(J):I,J,U,V=J,I,V,U
        if len(I)==1:return
        P=self.P
        W=[(P[z],v) for z,v in zip(J,V)]
        for t,u in zip(I,U):
            a=P[t]
            js=[v for z,v in W if (a^z).bit_count()<=d]
            if len(js)<len(J):
                self.solver.add_clause([-u]+js);self.nc+=1
    def grow(self,E,add_near=True):
        n0=len(self.edges)
        fresh=set()
        for x,y in E:
            if x not in self.nodes:fresh.add(x)
            if y not in self.nodes:fresh.add(y)
            self.edge(x,y)
        if add_near:
            for x in sorted(fresh):
                for i in range(len(self.width)):
                    y=x^(1<<i)
                    if y in self.nodes:self.edge(x,y)
        return len(self.edges)-n0
    def init(self,t):
        ids=np.flatnonzero((self.C>1)&(self.C<=t)).tolist()
        for x in ids:
            self.lits(x)
            for i in range(len(self.width)):
                y=x^(1<<i)
                if y in self.nodes:self.edge(x,y)
    def collect(self,ids,vals,cap=8,bad=80,mode=0,limit=2000000):
        ids=np.asarray(ids,dtype=np.int32);vals=np.asarray(vals,dtype=np.int32)
        info=np.zeros(10,np.int32)
        fn=seplib.separate
        rc=fn(self.N,len(self.Y),len(self.width),ptr(self.width),ptr(self.d),ptr(self.B),ptr(self.c),
          ptr(self.D),ptr(self.C),ptr(self.order),ptr(self.out),ptr(ids),ptr(vals),len(ids),
          self.seed,cap,mode,ptr(self.events),len(self.events),bad,limit,ptr(info))
        return rc,info[:8].tolist()
    def save(self):
        assert (self.out>=0).all()
        z=packed(self.R,self.Y)[self.out,0]
        meta=dict(n=self.n,vector=self.v,k=1,mode='full',reduced=False,format='uint64-le')
        path=f'certificates/{self.tag}_full.u64.gz'
        with gzip.open(path,'wb') as f:
            f.write(json.dumps(meta).encode()+b'\n');f.write(z.astype('<u8').tobytes())
        print('verified',fullcheck(path,self.v),flush=True)
    def run(self,stem,rounds=300,t=0,seconds=300,cap=10,bad=150,mode=0,resume=True):
        path=Path(f'tmp/lazy_{stem}.npz')
        start=time.monotonic()
        if t:self.init(t)
        if resume and path.exists():
            with np.load(path) as f:
                self.grow(f['E'].tolist())
        print('init',stem,len(self.nodes),len(self.edges),flush=True)
        for step in range(rounds):
            prev=time.monotonic()
            self.solver.conf_budget(50000)
            status=self.solver.solve_limited()
            if status is not True:
                print('SAT return',status,'stats',self.solver.accum_stats(),flush=True)
                break
            model=self.solver.get_model()
            ids=[];vals=[]
            for x,(lab,ls) in self.nodes.items():
                if len(ls)==1:continue
                ids.append(x)
                j=next(i for i,v in enumerate(ls) if model[abs(v)-1]==v)
                vals.append(lab[j])
            sol=time.monotonic()
            rc,info=self.collect(ids,vals,cap,bad,mode)
            now=time.monotonic()
            if rc==0 and info[5]==self.N:
                print('FOUND',step,'sec',now-start,flush=True)
                self.save()
                return True
            if rc<=0:print('code',rc,info,flush=True);break
            extra=self.grow(self.events[:rc].tolist())
            end=time.monotonic()
            if step%5==0 or step<5 or not extra:
                print('round',step,'v/e/c',len(self.nodes),len(self.edges),self.nc,'new',extra,'raw',rc,'bad,guesses,dirty,log,scan,badid,fix',info,
                      'sec',[round(k,2) for k in (sol-prev,now-sol,end-now,end-start)],flush=True)
            if step%20==0 or not extra or end-start>seconds:
                e=np.array([[z>>20,z&1048575] for z in self.edges],np.int32)
                np.savez(path,E=e,ids=np.array(ids,np.int32),vals=np.array(vals,np.int32))
            if not extra or end-start>seconds:break
        return False
    def __del__(self):
        if hasattr(self,'solver'):self.solver.delete()
if __name__=='__main__':
    L=Lazy(seed=int(sys.argv[2]))
    L.run(sys.argv[1],*map(int,sys.argv[3:]))
