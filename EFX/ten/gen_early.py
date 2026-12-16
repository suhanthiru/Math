"""Untrusted discovery of preliminary size proofs by enumerating exchanges.
No part of this generator is called by either replayer.
"""
from pathlib import Path
from collections import Counter
from itertools import permutations,product
import json, gzip, os, argparse, sys, time, gc
from earlier import cases, start, HERE
from pure import N,items,gt,normalize,need,orders,leaf,menu,arithmetic
from emit import drup
from pysat.solvers import Solver

def sub(m):
    s=m
    while s:
        yield s
        s=(s-1)&m

def word(y,mask):
    need(sum(b.bit_count() for b in y)==sum(y).bit_count(),'overlap')
    return ''.join(next((str(i) for i in N if y[i]&h),'4') for h in items[1023])+(format(mask,'x') if mask else '')

class Case:
    def __init__(self,code,rule):
        self.code=code;self.rule=rule
        self.nums={};self.atoms=[None];self.seen=set()
        self.rows=[];self.clauses=[]
        self.x,facts=start(code,4,rule)
        self.pool=items[1023-sum(self.x)]
        for q in sorted(facts,key=lambda c: sorted(c)):self.add(q,['F',sorted(q)])

    def add(self,q,row):
        if q is None or q in self.seen:return
        self.seen.add(q)
        c=[]
        for z in sorted(q,key=lambda z:(abs(z),z<0)):
            k=abs(z)
            if k not in self.nums:
                self.nums[k]=len(self.atoms)
                self.atoms.append(k)
            c.append(self.nums[k] if z>0 else -self.nums[k])
        self.clauses.append(c)
        self.rows.append(row)

    def A(self,*lits):
        q=normalize(lits)
        if q is None or q in self.seen:return
        z=sorted(q)
        ws=[lits.count(v) for v in z]
        self.add(arithmetic(z,ws),['A',z] if max(ws)==1 else ['A',z,ws])

    def triangle(self,i,a,b,c):
        if len({a,b,c})==3:self.A(gt(i,a,b),gt(i,b,c),gt(i,c,a))

    def M(self,y,gate=0,mask=None):
        if y==self.x:return
        if mask is None:mask=sum(1<<i for i in N if y[i]!=self.x[i])
        w=word(y,mask)
        self.add(menu(self.x,self.rule,w,gate),['M',w,gate])

    def simple(self):
        x=self.x
        # Length-zero shifts on each offered set.
        for j in N:
            for f in self.pool:
                full=x[j]+f
                for h in sub(full):
                    y=x.copy();y[j]=h
                    self.M(y)
                    for g in items[full-h]:
                        for i in N:
                            if h!=x[i] and h+g!=x[i]:
                                self.A(gt(i,x[i],h),gt(i,h+g,x[i]))

    def cycles(self):
        x=self.x
        large=[i for i in N if x[i].bit_count()>=2]
        # When there are enough labels fix a different one at each target.
        labels={j:([self.pool[large.index(j)]] if len(self.pool)>=len(large) else self.pool)
                for j in large}
        offers=[[(0,b)]+[(f,t) for f in labels.get(j,[]) for t in sub(b) if t!=b]
                for j,b in enumerate(x)]
        for n in range(2,5):
            for cy in permutations(N,n):
                if min(cy)!=cy[0]:continue
                for links in product(*(offers[j] for j in cy)):
                    y=x.copy()
                    paid=set()
                    for m,j in enumerate(cy):
                        i=cy[m-1]
                        f,b=links[m]
                        prev,t=links[m-1]
                        q=x[i]-t
                        if f and prev and b.bit_count()==q.bit_count()==1 and (prev==f or x[i].bit_count()==2):
                            self.triangle(i,x[i],b+f,t+f)
                            f=q
                        elif f:
                            if f in paid:break
                            paid.add(f)
                        y[i]=b+f
                    else:self.M(y)

    def last(self,y,lose,gain):
        x=self.x
        need(y[gain]!=x[gain] and y[lose]!=x[lose],'priority roles')
        mask=sum(1<<k for k in N if y[k]!=x[k] and k!=lose)
        if sum(y)==1023:
            self.M(y,mask=mask)
            return
        for gate,p in enumerate(orders,2):
            if p.index(gain)<p.index(lose):self.M(y,gate,mask)

    def two(self,lose=None):
        x=self.x; f=self.pool[0]
        def shift(w,path,parcel):
            y=w.copy()
            for a,b in zip(path,path[1:]):y[a]=w[b]
            y[path[-1]]=parcel
            return y
        for i,j in ((2,3),(3,2)):
            if lose is not None and i!=lose:continue
            # j to p_i with ordinary steps, then p_i takes P_i.
            # If p_i is a singleton holder it can choose X_i or P_j.
            for n in range(3):
                for seq in permutations([0,1],n):
                    path=(j,)+seq
                    tail=path[-1]
                    for t in sub(x[i]):
                        if t==x[i]:continue
                        P=f+t
                        y=shift(x,path,P);y[i]=x[j]
                        self.last(y,i,j)
                        for g in items[P]:
                            self.A(gt(i,x[j],P-g),gt(i,P,x[j]))
                    if not seq or lose is not None:continue
                    for t in sub(x[j]):
                        if t==x[j]:continue
                        P=f+t
                        self.last(shift(x,path,P),tail,j)
                        for g in items[P]:
                            for h in items[x[i]]:
                                self.A(gt(tail,x[i],P-g),gt(tail,P,x[i]-h))
                        for extra in [()]+[(v,) for v in [0,1] if v not in seq]:
                            self.last(shift(x,path+(i,)+extra,P),tail,j)

            # Replace X_i by the claimed portion. Reallocate along every
            # simple path from j using a single released good.
            for t in sub(x[i]):
                if t==x[i]:continue
                P=f+t
                w=x.copy();w[i]=P
                q=items[x[i]-t][0]
                full=x[j]+q
                for k in N:
                    if k!=i:self.triangle(i,x[i],w[k],P)
                for g in items[x[j]]:
                    self.A(gt(i,P,x[j]-g),gt(i,x[j],P))
                for h in sub(full):
                    for g in items[full-h]:
                        for k in N:
                            if h!=w[k] and h+g!=w[k]:
                                self.A(gt(k,w[k],h),gt(k,h+g,w[k]))
                    for n in range(4):
                        for rest in permutations([i,0,1],n):
                            path=(j,)+rest
                            y=shift(w,path,h)
                            if y[j]==x[j]:continue
                            self.last(y,i,j)
                            if y[i]!=P:
                                for k in N:
                                    if k==i:continue
                                    for g in items[y[k]]:
                                        self.triangle(i,y[k]-g,P,y[i])

    def status(self):
        with Solver(name='g42',bootstrap_with=self.clauses) as s:
            sat=s.solve()
            print(self.code,'SAT' if sat else 'UNSAT',len(self.rows),len(self.atoms),
                  dict(Counter(r[0] for r in self.rows)),s.accum_stats()['conflicts'],flush=True)
            if sat:self.truth={self.atoms[t] for t in s.get_model() if t>0 and t<len(self.atoms)}
            return sat

    def finish(self,path):
        hints=drup(self.clauses,len(self.atoms),'g42',0)
        lines=[]
        remap={}
        for h in hints:
            if len(h)==1:r=self.rows[h[0]-1]
            else:
                at=h.index(0)
                r=['R',[(self.atoms[a] if a>0 else -self.atoms[-a]) for a in h[1:at]],
                    [remap[i] for i in h[at+1:]]]
            remap[h[0]]=len(lines)
            lines.append(r)
        doc=dict(case=self.code,order=4,rule=self.rule,lines=lines)
        stats=leaf(doc,start)
        raw=json.dumps(doc,separators=(',',':')).encode()
        out=gzip.compress(raw,6,mtime=0)
        path.mkdir(exist_ok=True)
        (path/(self.code+'.json.gz')).write_bytes(out)
        print(self.code,'checked',len(out),dict(stats),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('names',nargs='*')
    p.add_argument('--out',type=Path,default=HERE/'preliminary')
    p.add_argument('--skip',action='store_true')
    a=p.parse_args()
    for code in a.names or sorted(cases):
        if len(code)==4:code='T'+code+'sxxxx'
        if a.skip and (a.out/(code+'.json.gz')).exists():continue
        c=Case(code,7 if code[1:5] in ('1125','1134') else 2)
        c.simple()
        c.cycles()
        if c.rule==7:c.two()
        if not c.status():
            c.finish(a.out)
        del c
        gc.collect()

if __name__=='__main__':main()
