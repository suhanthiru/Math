"""Testing aggregate restrictions for an order-45 graph with min m >= 18."""
import sys,os
sys.path.insert(0,'../.solver')
os.environ['OPENBLAS_NUM_THREADS']='1'
from collections import Counter
from itertools import product
import numpy as np
import highspy as hs
from functools import lru_cache
class Program:
    def __init__(self):
        self.u=hs.Highs()
        self.u.setOptionValue('threads',1)
        self.u.setOptionValue("output_flag",False)
        self.aff={};self.cols=[];self.val=[]
    def add(self,key,coef,limit=45):
        self.cols.append(key)
        self.val.append(Counter(coef))
        self.u.addCol(-coef.get('gain',0),0,limit,0,[],[])
    def row(self,coef,lo=-1e6,hi=1e6):
        if type(coef)!=dict:coef={coef:1}
        k=[];a=[]
        for i,v in enumerate(self.val):
            x=sum(mult*v[name] for name,mult in coef.items())
            if x:k.append(i);a.append(x)
        self.u.addRow(lo,hi,len(k),k,a)
    def exact(self,key,b):self.row(key,b,b)
    def solve(self):
        self.u.run()
        if self.u.getModelStatus()!=hs.HighsModelStatus.kOptimal:return -1e8,[]
        return -self.u.getObjectiveValue(),[(name,round(y,3)) for name,y in zip(self.cols,self.u.getSolution().col_value) if y>1e-6]

@lru_cache(None)
def opts(r,p,opcheck=True):
    q=r-p;diff=p-q
    out=[]
    for s in range(0,min(r,18)+1,2):
        for L in (0,2,4):
            H=s-L
            if not 0<=H<=14:continue
            oppmax=(21,12,10)[L//2] if opcheck else 21
            diffx=(diff-s)//2
            lo=max(0,-diffx,(r-24-diffx+1)//2)
            hi=min(oppmax,q,p-1-diffx,(21-diffx)//2)
            if lo>hi:continue
            # F + O = r/2 - 6 + (L + K)/2 - b, where b=a_i(Ea)_i.
            # K=s + 2*n2 + 6*n3 <= r-12-2L+s.
            kcap=min(r-12-2*L+s, L+3*H)
            if kcap<s:continue
            # b>=-min(q, s, number of incident ones)
            # if K-s is l, then at least l/2 in incident weight belongs to non-ones
            high=r//2-6+(L+kcap)//2+min(s-(kcap-s)//2,q)
            high=min(high,r//2-6+s//2+L//2+s)
            req=max(lo,4*diffx-14,5*diffx-(19 if L==4 else 18),2*diffx-8+lo)
            if req>high:continue
            out.append((s,L,lo,hi))
    return tuple(out)
def result(r,p,zmin=0,zmax=0,pupper=45,opcheck=True):
    q=r-p
    u=Program()
    for a,m in enumerate([p,q]):
        for s,L,lo,hi in opts(r,m,opcheck):
            if not s and (a or not zmax):continue
            u.add((a,s,L),{a:1,('t',a):s,'s':s,'z':int(s==0),'t':s,'l':L,'h':s-L,
                    'lo':lo,'hi':hi,'gain':s*s+2*s,
                    ('eo',a):min(s,r-m-(zmin if a else 0)),('hit',a):min(r-m,4,s),
                    'loedge':min(L,hi),'hiedge':min(s-L,r-m-lo)})
    for s in range(0,min(16,r)+1,2):
        u.add(('R',s),{2:1,'s':s,'perfect':int(s==0),'gain':s*s})
    u.add('opp',{'opp':1,'gain':8},p*q)
    u.add('same',{'same':1,'gain':-8},3*r//2)
    u.exact(0,p);u.exact(1,q);u.exact(2,45-r)
    u.exact('s',3*r)
    u.row('z',zmin,zmax)
    u.row('perfect',0,pupper)
    u.row({'lo':1},hi=p*q);u.row({'hi':1},lo=p*q)
    for key in (('eo',0),('eo',1),'loedge','hiedge'):
        u.row({key:1,'opp':-1},0)
    u.row({'opp':1,'same':1,'t':-1},-1.5*r)
    u.row({'opp':2,'same':2,'t':-1},hi=0)
    if 'int' in sys.argv:
        for col in range(len(u.cols)):u.u.changeColIntegrality(col,hs.HighsVarType.kInteger)
    value,sol=u.solve()
    return value+(2*p-r)**2-48*r,sol
def cases(r,p,opcheck=True):
    q=r-p
    if p>=q:
        yield 0,result(r,p,opcheck=opcheck)
    for lb,ub,pcap in [(1,1,21),(2,4,10),(5,11,4),(12,13,1),(14,p,0)]:
        if lb>p:continue
        yield lb,result(r,p,lb,min(p,ub),pcap,opcheck)
if __name__=='__main__':
    for r,p,low,high in [(36,24,14,24),(38,24,14,24),(38,25,14,25),(40,25,14,25),(40,26,14,26),(42,26,14,26),(42,13,5,11)]:
        for z in range(low,high+1):
            score,sol=result(r,p,z,z,0 if low==14 else 4,True)
            if score>=-.001 or (r,p)==(42,13):print(r,p,z,round(score,2),sol if p==13 else '',flush=True)
