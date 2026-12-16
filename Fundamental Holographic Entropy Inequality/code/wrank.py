"""Complete the certificate for a lift of V7 or F7 using the 128 new coordinates."""
from hrank import *
from rootcut import states
from orbitrank import actions,old,image
from drops import project,embed,indices
from support import null
from tangent import ll

def shape(A):
    return coords(8)(np.asarray(A,dtype=np.int64))
def up(d):
    h=128
    T=collections.Counter()
    for k,a in enumerate(d):
        m=([0]+masks(7))[k]
        if m:T[m]-=int(a)
        T[m+128]+=int(a)
    return np.array([T[m] for m in masks(8)])
class Manager:
    def __init__(self,tag):
        self.tag=tag
        self.name=tag.replace(':','_')
        self.q=np.array(load(tag))
        self.root=Path(f'tmp/htree_{self.name}.json')
        f=json.loads(self.root.read_text())
        self.G=f['graphs']
        self.R=f['values']
        self.type=tag.split('_')[0]
        self.base=np.array(hipvec(self.type.replace('p',"'")))
        assert project(self.q.tolist(),[7])==self.base.tolist()
        self.prior=previous(tag)
        self.t=time.monotonic()
        self.file=Path('tmp/ww_'+self.name+'.jsonl')
        self.update()
        if self.file.exists():
            saved=list(map(json.loads,self.file.read_text().splitlines()))
            for g in saved:self.include(g,False)
        self.update()
        print(self.tag,'rank',126+len(self.R),'sec',self.time(),flush=True)
    def time(self):return round(time.monotonic()-self.t,2)
    def update(self):
        self.N=null(shape(self.R))
        assert len(self.N)==128-len(self.R)
        self.V=np.array([up(d) for d in self.N]) if len(self.N) else np.zeros((0,255),int)
    def include(self,g,save=True):
        s=flowcut(g,8)
        assert not np.dot(s,self.q)
        if not (self.V@s).any():return False
        if save:
            with self.file.open('a') as f:print(json.dumps(g,separators=(',',':')),file=f)
        self.G.append(g);self.R.append(s);self.update()
        print(self.tag,'improved',126+len(self.R),'vertices',g['vertices'],'sec',self.time(),flush=True)
        return True
    def show(self):
        if not len(self.N):return
        try:n=ll(self.N)
        except Exception:n=self.N
        for d in n:
            print('dir',sum(abs(d)),','.join(''.join('ABCDEFG'[j] for j in range(7) if m>>j&1)+'='+str(int(y)) for m,y in zip([0]+masks(7),d) if y),flush=True)
    def finish(self):
        if len(self.R)<128:return
        z=check(self.prior+self.G,8,self.q.tolist())
        assert z[-128:]==self.R
        print('SUCCESS',self.tag,flush=True)
        Path('tmp/face_'+self.name+'.json').write_text(json.dumps(dict(parties=8,q=self.q.tolist(),graphs=self.G)))
def attach(p):
    for g in p.prior:
        if not len(p.N):break
        Z,e=states(g,8)
        assert e@p.q==0
        D=Z[:,[0]+[masks(8).index(m) for m in masks(7)]].copy()
        D[:,0]=-1
        # vertex pinned to one side costs a unit for attachment to the other side.
        F=(Z==1).astype(np.int32)
        high=np.array([i&128 for i in masks(8)])>0
        F[:,high]=(Z[:,high]==-1)
        for i in np.nonzero((F@p.q==0)&(F@p.V.T!=0).any(1))[0]:
            if i==7:continue
            w=dict(vertices=g['vertices'],edges=g['edges']+[[int(i),7,1]])
            p.include(w)
    print('attachment rank',126+len(p.G),p.time(),flush=True)
def orbits(p):
    P,J=actions()
    pool={}
    for g,e in old():
        key=tuple(sorted(e))
        if key not in pool or len(pool[key][0]['edges'])>len(g['edges']):pool[key]=g,np.array(e,np.int64)
    items=list(pool.values())
    Q=np.array([project(p.q.tolist(),[j]) for j in range(9)],np.int32)
    for i,(g,e) in enumerate(items[::-1]):
        if not len(p.N):break
        S=e[J].astype(np.int32)
        Z=S@Q.T
        assert Z.min()>=0
        for j in range(9):
            if j==7 or not len(p.N):continue
            T=np.flatnonzero(Z[:,j]==0)
            if not len(T):continue
            N=np.array([project(d.tolist(),[j]) for d in p.V],np.int64)
            A=S[T].astype(np.int64)@N.T
            bad=np.nonzero(A.any(1))[0]
            if len(bad):
                sel=pick(A[bad])
                for k in sel:
                    w=embed(image(g,P[T[bad[k]]]),8,[j])
                    p.include(w)
        if i%5==0:print('orbit',i,len(items),p.time(),flush=True)
    print('orbit rank',126+len(p.G),p.time(),flush=True)

def stars(p):
    W,S=starset(8,3,16)
    U=np.flatnonzero(S@p.q==0)
    V=S[U]@p.V.T
    if V.any():
        for i in pick(V):p.include(graphstar(8,W[U[i]]))
    print('star rank',126+len(p.G),p.time(),flush=True)

def run(tag):
    p=Manager(tag);p.show()
    for f in [stars,attach,orbits]:
        if len(p.N):f(p)
    p.show();p.finish()
if __name__=='__main__':
    for t in sys.argv[1:]:run(t)
