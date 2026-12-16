"""Untrusted proof generator for shapes (1,1,2,5) and (1,1,3,4).
Each branch can lower the floor of just one designated nonsingleton
holder. Lift its derivation to all priorities where the other holder is
earlier. The exported F/M/A/R proof requires no special checking rules.
"""
from pathlib import Path
import json,gzip,argparse,sys,time
from collections import Counter
from gen_early import Case,word
from earlier import start, HERE
from pure import menu,leaf,need,N,orders
from emit import drup

class One(Case):
    def __init__(self,code,lose):
        super().__init__(code,2)
        self.rule=7
        self.lose=lose
        self.gates=[k for k,p in enumerate(orders,2) if p.index(5-lose)<p.index(lose)]

    def last(self,y,lose,gain):
        x=self.x
        need(lose==self.lose and gain==5-lose and y[gain]!=x[gain] and y[lose]!=x[lose],'roles')
        mask=sum(1<<k for k in N if y[k]!=x[k] and k!=lose)
        if sum(y)==1023:
            self.M(y,mask=mask)
            return
        w=word(y,mask)
        gate=self.gates[0]
        q=menu(x,7,w,gate)
        if q is not None:
            self.add(q-{-gate},['M',w,gate])

    def branch(self,add):
        self.simple()
        self.cycles()
        self.two(self.lose)
        need(not self.status(),'branch did not close')
        hints=drup(self.clauses,len(self.atoms),'g42',0)
        flags={}
        for line in hints:
            k=line[0]
            if len(line)==1:
                r=self.rows[k-1]
                flags[k]=r[0]=='M' and r[2]!=0
            else:flags[k]=any(flags[j] for j in line[line.index(0)+1:])
        print('branch',self.lose,'steps',len(hints),'dependent',sum(flags.values()),flush=True)
        units={}
        local={}
        for gate in self.gates:
            for line in hints:
                k=line[0]
                if not flags[k] and k in local:continue
                if len(line)==1:
                    r=self.rows[k-1]
                    if flags[k]:r=['M',r[1],gate]
                else:
                    cut=line.index(0)
                    q=[self.atoms[z] if z>0 else -self.atoms[-z] for z in line[1:cut]]
                    if flags[k]:q.append(-gate)
                    r=['R',q,[local[t] for t in line[cut+1:]]]
                local[k]=add(r)
            if not flags[hints[-1][0]]:raise ValueError('unexpected unconditional proof')
            units[gate]=local[hints[-1][0]]
        return units

def make(code,dest):
    starttime=time.monotonic()
    lines=[];seen={}
    def add(r):
        key=json.dumps(r,separators=(',',':'))
        if key not in seen:
            seen[key]=len(lines)
            lines.append(r)
        return seen[key]
    disj=add(['F',list(range(2,26))])
    units={}
    for i in (2,3):
        units.update(One(code,i).branch(add))
    add(['R',[],[units[k] for k in range(2,26)]+[disj]])
    doc=dict(case=code,order=4,rule=7,lines=lines)
    del seen
    stats=leaf(doc,start)
    raw=json.dumps(doc,separators=(',',':')).encode()
    out=gzip.compress(raw,6,mtime=0)
    dest.mkdir(exist_ok=True)
    (dest/(code+'.json.gz')).write_bytes(out)
    print('checked',code,len(out),dict(stats),round(time.monotonic()-starttime,3),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=HERE/'early_source')
    p.add_argument('shapes',nargs='*')
    a=p.parse_args()
    for x in a.shapes or ['1125','1134']:make('T'+x+'sxxxx',a.out)
