"""Produce integer witnesses for low-root Gram inequalities.
The independent checker only needs the graph rows and the weighted integral vectors.
"""
import sys,os
sys.path.insert(0,'../.solver')
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
import highspy as hs
def read():
    for row in open(sys.argv[3]):
        n,*x=map(int,row.split())
        yield np.array([[(r>>j)&1 for j in range(n)] for r in x])
from extract import decode
from math import gcd
from functools import reduce
class Dual:
    def __init__(self,G,allow=0,price=2,beta=0,neg=1):
        self.n=n=len(G);self.m=m=44-n
        self.G=G;self.I,self.J=np.triu_indices(n,1)
        self.S=S=1-np.eye(n)-2*G
        self.K=np.zeros((n+1,n+1))
        self.K[:n,:n]=45*np.eye(n)-2-S@S
        self.K[:n,n]=self.K[n,:n]=22-n+2*(G.sum(axis=1)-10)
        self.K[n,n]=m
        self.power=np.zeros((n,n))
        self.nv=nv=n+len(self.I)+n
        self.p=price+beta*(G.sum(axis=1)-10);self.neg=neg;self.b=beta;self.alt=allow
        self.u=hs.Highs()
        self.u.setOptionValue('output_flag',False);self.u.setOptionValue('threads',1)
        cost=np.ones(nv);cost[:n]=-self.p; cost[-n:]=neg
        hi=np.full(nv,hs.kHighsInf);hi[:n]=1
        lo=np.zeros(nv);lo[:n]=-allow
        self.u.addCols(nv,cost,lo,hi,0,[],[],[])
        for i in range(n):self.u.addRow(0,hs.kHighsInf,2,[i,nv-n+i],[1.,1.])
        self.cuts=[];self.uniq=set()
    def cut(self,w):
        v=w[:-1];w0=w[-1]
        vec=np.concatenate((-4*v*(self.S@v-w0),8*v[self.I]*v[self.J],np.zeros(self.n)))
        rhs=round(w@self.K@w)-self.m*(int(sum(w))%2)
        return vec,rhs
    def add(self,w):
        z=sum(w)
        x=tuple(map(int,w))
        if x in self.uniq or tuple(-t for t in x) in self.uniq:return
        self.uniq.add(x)
        vec,rhs=self.cut(w)
        cols,=np.nonzero(vec)
        self.u.addRow(-hs.kHighsInf,rhs,len(cols),cols,-vec[cols])
        self.cuts.append((vec,rhs,x))
    def certificate(self,sol):
        n=self.n;pr=999;best=[]
        for digits in [2,3,4,5,6,7,8,9,10]:
            k=10**digits;weights=np.rint(-np.asarray(sol.row_dual[self.n:])*k).astype(np.int64)
            positive,=np.nonzero(weights>0)
            if not len(positive):continue
            z=np.zeros(self.nv,dtype=np.int64);v=0
            for j in positive:
                a,b,_=self.cuts[j];z+=weights[j]*a.astype(np.int64);v+=int(weights[j])*b
            K=max(k,max(z[n:]))
            p=self.p*K+z[:n]
            cost=(v+np.maximum(0,np.maximum(p,-p-self.neg*K)).sum())/K
            words=[(int(weights[j]),self.cuts[j][2]) for j in positive]
            if cost<pr:pr=cost;best=words
            if cost<self.goal:break
        return pr,best
    def optimize(self,goal=8.94,rounds=65):
        self.goal=goal; n=self.n;result=999;data=[];step=0
        for step in range(rounds):
            self.u.run()
            assert self.u.getModelStatus()==hs.HighsModelStatus.kOptimal
            sol=self.u.getSolution()
            val=self.u.getObjectiveValue()
            if val>-goal or step==rounds-1:
                pr,words=self.certificate(sol)
                if pr<result:result=pr;data=words
                if pr<goal:break
            x=np.array(sol.col_value);neg=x[:n]
            P=self.K.copy()
            P[:n,:n]-=2*self.S*(neg[:,None]+neg[None,:])
            P[self.I,self.J]+=4*x[n:-n];P[self.J,self.I]+=4*x[n:-n]
            P[:n,n]+=2*neg;P[n,:n]+=2*neg
            d,W=np.linalg.eigh(P);old=len(self.cuts)
            for a,v in zip(d,W.T):
                if a>=-.00001:break
                for q in (1,2,3,5,15,50,150):
                    w=np.rint(v*q/np.max(abs(v))).astype(np.int64)
                    if w@P@w<self.m*(int(sum(w))%2)-.00001:
                        self.add(w)
                        if q>=5:break
            if old==len(self.cuts):result,data=self.certificate(sol);break
        return result,data,len(self.cuts),step+1,val

def dump(f,g,words):
    masks=g@(1<<np.arange(len(g)))
    print('G',*masks,file=f)
    print('W',len(words),file=f)
    for weight,w in words:print(weight,*w,file=f)
    f.flush()
if __name__=='__main__':
    fn=sys.argv[1]
    with open(sys.argv[2]+'.cert','w') as f:
        for i,line in enumerate(open(fn)):
            x=decode(line.strip());n=len(x)
            g=np.array([[(r>>j)&1 for j in range(n)] for r in x])
            for beta in [0,-1,1,2]:
                for neg in [0,1]:
                    for price in [-4,-2,0,1,2,3,4,5,6,8,10]:
                        m=Dual(g,1,price=price,beta=beta,neg=neg)
                        p,w,c,t,v=m.optimize(-100,31)
                        print(i,price,beta,neg,round(p,6),len(w),c,t,round(v,4),flush=True)
                        print('P',i,price,beta,neg,file=f)
                        dump(f,g,w)
