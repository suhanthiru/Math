"""Conflict-clause extension search on F7. Only a checked table counts."""
import lazy
from lazy import *
lazy.seplib=ct.CDLL(str(Path('tmp/leaf.dll' if os.name=='nt' else 'tmp/leaf.so').resolve()))

class Leaf(Lazy):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.blocked=set()
        self.allnodes=set()
        self.db=[]
    def update(self,ng,init=False,neighbors=True):
        fresh=set()
        for clause in ng:
            key=tuple(sorted(set(tuple(z) for z in clause)))
            if not key:raise ValueError('empty conflict')
            if key in self.blocked:continue
            vars=[]
            for x,z in key:
                if x not in self.nodes:fresh.add(x)
                I,U=self.lits(x);vars.append(-U[I.index(z)])
            self.blocked.add(key);self.db.append(key)
            self.solver.add_clause(vars);self.nc+=1
        if neighbors:
            for x in sorted(fresh):
                for i in range(len(self.width)):
                    y=x^(1<<i)
                    if y in self.nodes:self.edge(x,y)
        return len(fresh)
    def run(self,tag='leaf',cap=6,bad=150,dur=240,mode=0,rounds=600,neighbors=True,init=0):
        file=Path(f'tmp/leaf_{tag}.json')
        trace=Path(f'tmp/leaf_{tag}.log')
        mark=time.monotonic()
        if init:self.init(init)
        if file.exists():self.update(json.loads(file.read_text()),True,neighbors)
        for step in range(rounds):
            t=time.monotonic()
            self.solver.conf_budget(100000)
            ok=self.solver.solve_limited()
            if ok is not True:
                print('solver',ok,step,self.solver.accum_stats(),flush=True)
                break
            model=self.solver.get_model()
            ids=[];vals=[]
            for x,(I,U) in self.nodes.items():
                if len(I)==1:continue
                ids.append(x)
                vals.append(next(z for z,v in zip(I,U) if model[abs(v)-1]==v))
            sol=time.monotonic()
            n,info=self.collect(ids,vals,cap,bad,12|mode)
            if n==0 and info[5]==self.N:
                print('TABLE',step,time.monotonic()-mark,flush=True)
                self.save()
                return True
            if n<=0:
                print('stopped',n,info,flush=True)
                break
            pieces=[]
            current=[]
            for x,z in self.events[:n].tolist():
                if x<0:pieces.append(current);current=[]
                else:current.append((x,z))
            prev=len(self.blocked)
            added=self.update(pieces,neighbors=neighbors)
            end=time.monotonic()
            sizes=[len(c) for c in pieces]
            log=[step,len(self.nodes),len(self.blocked),len(self.edges),len(self.blocked)-prev,added,min(sizes),round(sum(sizes)/len(sizes),1),max(sizes),info[0],info[2],info[5],info[-1],round(sol-t,3),round(end-sol,3),round(end-mark,2)]
            with trace.open('a') as f:print(*log,file=f)
            if step%10==0 or step<4 or prev==len(self.blocked):print(*log,flush=True)
            if step%20==0:file.write_text(json.dumps(self.db,separators=(',',':')))
            if prev==len(self.blocked) or end-mark>dur:break
        file.write_text(json.dumps(self.db,separators=(',',':')))
        return False
if __name__=='__main__':
    L=Leaf(seed=int(sys.argv[2]),solver='g4')
    L.run(sys.argv[1],*map(int,sys.argv[3:]))
