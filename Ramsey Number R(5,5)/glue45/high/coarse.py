"""Incidence projections at order 45. Numerical exploration only."""
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,product
from math import comb
import os,sys
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../.solver')
import numpy as np
import highspy as hs

def bits(x):
    while x:
        low=x&-x;yield low.bit_length()-1;x^=low

class Model:
    def __init__(self):
        self.vars=[];self.co=[];self.keys={};self.labels=[];self.lo=[];self.hi=[];self.nz=[];self.starts=[]
        self.row('n',45,45)
    def row(self,name,l=0,h=0):
        if name not in self.keys:
            self.keys[name]=len(self.labels);self.labels.append(name)
            self.lo.append(l);self.hi.append(h)
        return self.keys[name]
    def add(self,var,col):
        self.vars.append(var);self.starts.append(len(self.nz))
        for i,a in col.items():
            if a:self.nz.append((self.row(i),a))
    def finish(self):
        print('model',len(self.labels),len(self.vars),len(self.nz),flush=True)
        l=hs.Highs();l.setOptionValue("output_flag",False);l.setOptionValue('threads',1)
        l.addRows(len(self.lo),self.lo,self.hi,0,[],[],[])
        self.starts.append(len(self.nz));n=len(self.vars)
        ix,v=zip(*self.nz)
        l.addCols(n,np.zeros(n),np.zeros(n),np.full(n,hs.kHighsInf),len(self.nz),self.starts,ix,v)
        self.lp=l
    def solve(self,goal,sign=1,show=False):
        c=np.array([sign*goal(i) for i in self.vars])
        self.lp.changeColsCost(len(self.vars),np.arange(len(self.vars),dtype=np.int32),c)
        self.lp.run()
        st=self.lp.getModelStatus()
        if st!=hs.HighsModelStatus.kOptimal:
            print('status',st,flush=True);return False
        x=self.lp.getSolution();ans=self.lp.getObjectiveValue()*sign
        print('bound',ans,flush=True)
        if show:
            v=defaultdict(Counter)
            for j,z in zip(self.vars,x.col_value):
                if z<=1e-7:continue
                if j[0]=='p':v['p'][j[1:]]+=z
                if j[0]=='e':
                    v['e'][j[1:5]]+=z
                    v['m'][j[3:5]]+=z
                if j[0]=='q':v['q'][j[1]]+=z
            for key,b in v.items():
                print(key,' '.join(f'{t}:{z:.2f}' for t,z in b.most_common(20)),flush=True)
        return True

def color(v):return tuple(sorted(v))
def link(g):
    d=[a.bit_count() for a in g]
    e=Counter();s=Counter()
    for i in range(len(g)):
        for j in bits(g[i]&((1<<i)-1)):e[color((d[i],d[j]))]+=1
    for a in combinations(range(len(g)),4):
        m=sum(1<<i for i in a)
        if all(g[i]&m==0 for i in a):
            z=sum(r&m==m for r in g)
            assert z<=2
            s[z]+=1
    return e,s

def setup(minm=18,maxc=13,norm=True,trim=False):
    o=Model()
    o.row('r',0,44)
    o.row('imbalance',0,44**2)
    o.row('imbalance2',0,hs.kHighsInf)
    for a in (0,1):
        for sp in range(0,1+(14 if a else 8),2):
            for sm in range(0,1+(4 if a else sp),2):
                s=sp+sm
                v=Counter({'n':1,'r':a,'imbalance':a,'imbalance2':43*a,'excess':s-3*a})
                for b,w in [(a,sp),(-a,sm)]:
                    v['ends',b]+=22+b
                    v['slack',b]+=w
                v['near',a]+=s-a
                if norm:v['norm']=s*s+2*a*s-47*a
                o.add(('p',a,sp,sm),v)
    for j,line in enumerate(open('../r35.txt')):
        k,*c=map(int,line.split())
        if k<10 or k>maxc:continue
        f,z=link(c);m=sum(f.values())
        if m<minm:continue
        for a,b in combinations_with_replacement((-1,0,1),2):
            v=Counter()
            for d1,d2 in [(a,b),(b,a)]:
                v['ends',d1]-=1
                v['slack',d1]-=k-10
                v['near',abs(d1)]-=d2
            if norm:v['norm']=2*(1-4*(k-10))*a*b
            v['imbalance']=2*a*b;v['imbalance2']=-2*a*b
            for t,n in f.items():
                v['inc',a,b,k-10,t]+=n
            for u,n in z.items():v['op',u]+=n
            o.add(('e',a,b,k,m,j),v)
    for line in open('quad.txt'):
        raw=list(map(int,line.split()));t,a,d,h=tuple(raw[:4]),raw[4:8],raw[8:14],raw[14]
        if max(d)>maxc-10:continue
        v=Counter()
        for k,(i,j) in enumerate(combinations(range(4),2)):
            p,q=sorted((a[i],a[j]))
            other=tuple(t[b] for b in range(4) if b!=i and b!=j)
            v['inc',p,q,d[k],other]-=1
        v['h',h]=1
        o.add(('q',t,h),v)
    for line in open('profiles.txt'):
        n,*z=map(int,line.split())
        v=Counter({('h',n):-1})
        for i,a in enumerate(z):v['op',i]-=a
        o.add(('d',n,tuple(z)),v)
    o.finish()
    return o
if __name__=='__main__':
    for c in (10,11,12,13):
        for m in (18,19):
            print('maxc',c,'minm',m,flush=True)
            lp=setup(m,c)
            if lp.solve(lambda v: v[1] if v[0]=='p' else 0,1,True):
                lp.solve(lambda v: v[1] if v[0]=='p' else 0,-1)
                lp.solve(lambda v: int(v[0]=='q'),-1)
