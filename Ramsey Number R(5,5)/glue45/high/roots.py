import sys,os
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../.solver')
from itertools import combinations
from collections import Counter
import numpy as np
import highspy as hs
def read():
    for row in open('discovery18.txt'):
        n,*x=map(int,row.split())
        yield np.array([[(r>>j)&1 for j in range(n)] for r in x])
class Cuts:
    def __init__(self,G,cap=3):
        self.n=n=len(G);assert n==21
        self.m=m=44-n
        self.g=G
        self.st=G.sum(axis=1)-10
        self.I,self.J=np.triu_indices(n,1)
        self.S=S=1-np.eye(n)-2*G
        self.nv=nv=2*n+len(self.I)
        self.zero=np.zeros(nv)
        self.ia=np.arange(n);self.ib=n+self.ia
        self.ie=np.arange(2*n,nv)
        self.delta=np.zeros((n,n))
        # coefficients minus and plus. incidence of edge excess.
        self.c=np.zeros((n,nv))
        self.c[self.I,self.ie]=1
        self.c[self.J,self.ie]=1
        self.e=self.c.sum(axis=0)/2
        self.a=self.zero.copy();self.a[:n]=-1;self.a[n:2*n]=1
        self.pos=self.a.clip(0)
        self.neg=self.pos-self.a
        self.abs=self.pos+self.neg
        self.u=hs.Highs()
        self.u.setOptionValue("output_flag",False)
        self.u.setOptionValue("threads",1)
        hi=np.ones(nv)
        inter=G@G
        hi[2*n:]=np.where(G[self.I,self.J],np.minimum(cap,inter[self.I,self.J]-1),cap)
        self.u.addCols(nv,self.zero,self.zero,hi,0,[],[],[])
        for i in range(n):
            x=self.zero.copy();x[i]=x[n+i]=1
            self.ineq(x,1)
            for color,indicator in ((1,i),(0,n+i)):
                x=self.c[i].copy()
                x[self.ie]*=G[self.I,self.J]==color
                side=14 if color==0 else 14-self.st[i]
                low=4 if color==0 else 4-self.st[i]
                x[indicator]=side-low
                self.ineq(x,side)
        for a,b,j in zip(self.I,self.J,self.ie):
            for y in (a,b):
                x=self.zero.copy();x[j]=1
                i=y if G[a,b] else n+y
                x[i]=cap-1
                self.ineq(x,cap)
        self.q=np.zeros((n+1,n+1))
        self.q[:n,:n]=45*np.eye(n)-2-S@S
        self.q[n,:n]=self.q[:n,n]=1+2*self.st
        self.q[n,n]=m
    def ineq(self,x,r):
        q,=np.nonzero(x)
        self.u.addRow(-hs.kHighsInf,float(r),len(q),q,x[q])
    def vector(self,w,parity=True):
        n=self.n
        v=w[:n]
        g=self.zero.copy()
        g[:n]=-4*v*(self.S@v-w[n])
        g[n:2*n]=-g[:n]
        g[2*n:]=8*v[self.I]*v[self.J]
        r=w@self.q@w
        if parity and int(w.sum())%2==1:r-=self.m
        self.ineq(-g,r)
    def solve(self,obj,steps=20):
        n=self.n
        self.u.changeColsCost(self.nv,np.arange(self.nv),obj)
        c=0
        for i in range(steps):
            self.u.run()
            if self.u.getModelStatus()!=hs.HighsModelStatus.kOptimal:
                return 'bad '+str(self.u.getModelStatus())
            x=np.array(self.u.getSolution().col_value)
            a=x[n:2*n]-x[:n]
            e=np.zeros((n,n))
            e[self.I,self.J]=e[self.J,self.I]=x[2*n:]
            K=self.q.copy()
            K[:n,:n]+=2*self.S*(a[:,None]+a[None,:])+4*e
            K[n,:n]-=2*a;K[:n,n]-=2*a
            d,w=np.linalg.eigh(K)
            for lam,v in zip(d,w.T):
                if lam>=-1e-4:break
                self.vector(v,False);c+=1
                for scale in (1,2,3):
                    trial=np.rint(v*scale/np.max(abs(v)))
                    if trial@K@trial<self.m*(int(trial.sum())%2)-1e-5:
                        self.vector(trial);c+=1;break
            if d[0]>-1e-4:break
        return tuple(round(float(y),3) for y in (obj@x,d[0],self.e@x,self.a@x,self.abs@x,c))
if __name__=='__main__':
    for i,g in enumerate(read()):
        m=Cuts(g)
        ev=np.linalg.eigvalsh(m.q)
        print(i,'zero',np.round(ev[:3],2),'degree',g.sum()//2,'min E',m.solve(m.e,30),'min a',m.solve(m.a,8),'max a',m.solve(-m.a,8),flush=True)
