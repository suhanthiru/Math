"""Search for failures of proposed one-generation invariants in triple blocks.
Search only. A failure refutes the local condition tested, not the TSP conjecture.
Each old side is grouped by current exchange row and the next named subset.
A new label has current row, column, next subset bit on left and on right.
"""
from itertools import product
from fractions import Fraction as Q
import os, time
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
import argparse

def bits(n,r):
    return [(n>>i)&1 for i in range(r)]

def terms(mode):
    # X = old group 1 color, then marked subgroup colors of old groups 0 and 1
    s=np.array(list(product(range(4),repeat=6)),np.int8)
    s=s[s[np.arange(len(s)),np.argmax((s==1)|(s==2),axis=1)]!=2]
    if mode=='avoid':
        s=s[(s[:,1]==0)&(s[:,4]==0)]
    k=np.array([bits(i,4) for i in range(16)],np.int8)
    i,j=np.indices((16,16)).reshape(2,-1)
    choices=(np.eye(16,dtype=np.int8)[i]|np.eye(16,dtype=np.int8)[j])
    cost=np.hstack((choices,np.zeros((256,2),dtype=np.int8)))
    children=np.zeros((len(s),256,2),np.int8)
    ok=np.ones((len(s),256),bool)
    old=np.zeros((len(s),8),np.int8)
    for side in range(2):
        X,H0,H1=s[:,3*side:3*side+3].T
        old[:,side*4:side*4+4]=np.array([3^X^H0,H0,X^H1,H1]).T
        Y=np.array([k[i,side]*1 ^ k[j,side]*2])[0]
        new=(3^X[:,None])^Y[None,:]
        ok &= new!=0
        for t,H in enumerate((H0,H1)):
            group=k[:,2+side]*(k[:,side]==1-t)
            U=H[:,None]^(group[i]|(2*group[j]))[None,:]
            children[:,:,side]|=(U==new)
            if mode=='avoid' and t==1:ok &= (U!=new)
    if mode=='avoid':children[:]=0
    return s,k,old,cost,children,ok

def system(s,k,old,mode='union'):
    n=len(s);l=n+26
    # Scale masses by two, block probabilities still sum to one.
    lp=[]
    def row():return np.zeros(l)
    p=row();p[:n]=1
    m=np.eye(26,l,k=n)[:16];b=np.eye(26,l,k=n)[16:24];t=np.eye(26,l,k=n)[24:]
    e=[p,m.sum(0)];r=[1,2]
    def prob(a):
        w=row();w[:n]=a;return w
    for z in range(8):lp.append(prob(old[:,z]!=0)-b[z])
    for side in range(2):
        f=b[4*side:4*side+4]
        e.extend([f.sum(0),f[2]+f[3]-k[:,side]@m]);r.extend([2,0])
        lp.append(k[:,side]@m-p)
        for a in range(2):
            # named set in L_a + K_{1-a}
            q=f[2*a+1]+((k[:,side]!=a)*k[:,2+side])@m
            lp.extend([q-t[side],q-p])
        if mode in ('group','all'):
            # bound the total color event on old requests
            lp.append(prob(s[:,3*side]==3)-(f[2]+f[3])/2)
        if mode in ('all','small'):
            for mask in range(1,15):
                a=np.array(bits(mask,4))
                w=np.bitwise_xor.reduce(old[:,4*side:4*side+4]*a[None,:],axis=1)
                if mode=='all' or sum(a)==1:lp.append(prob(w==3)-a@f/2)
    u=((s[:,0]==3)|(s[:,3]==3))
    lp.append(prob(u)-((k[:,0]|k[:,1])@m))
    return np.array(lp), np.zeros(len(lp)),np.array(e),np.array(r)

def solve(obj,sys,b=(0,None)):
    a,r,e,t=sys
    out=linprog(-obj,A_ub=a,b_ub=r,A_eq=e,b_eq=t,bounds=b,method='highs-ds')
    if not out.success:raise RuntimeError(out)
    return out.x

class Test:
    def __init__(self,mode):
        self.s,self.k,self.old,self.cost,self.child,self.ok=terms(mode)
        self.sys=system(self.s,self.k,self.old,mode)
        self.n=len(self.s)
    def obj(self,dual):
        d=(self.cost@dual)[None,:]+dual[16]*self.child[:,:,0]+dual[17]*self.child[:,:,1]
        d[~self.ok]=42
        return np.concatenate((d.min(axis=1),-dual[:16],np.zeros(8),-dual[16:]))
    def dual(self,x):
        keep=np.flatnonzero(x[:self.n]>1e-8)
        s,k=np.nonzero(self.ok[keep,:])
        cost=self.cost[k,:].copy()
        cost[:,16:]=self.child[keep[s],k]
        a=np.hstack((-cost,np.eye(len(keep))[s]))
        e=np.zeros((1,a.shape[1]));e[0,:18]=1
        o=np.concatenate((-x[self.n:self.n+16],-x[-2:],x[keep]))
        return solve(o,(a,np.zeros(len(s)),e,[1]))[:18]
    def show(self,x,d):
        def nz(y):
            return [(int(i),str(Q(float(y[i])).limit_denominator(10000))) for i in np.flatnonzero(y>1e-7)]
        for i,v in nz(x[:self.n]):
            print(v,'old',''.join(map(str,self.old[i])),'colors',''.join(map(str,self.s[i])))
        print('m',nz(x[self.n:self.n+16]),'ext',nz(x[-10:-2]),'new',nz(x[-2:]),'dual',nz(d),flush=True)
    def run(self,steps,seed):
        rng=np.random.default_rng(seed);peak=0;bad=0;st=time.time()
        for i in range(steps):
            if i%2:
                o=rng.normal(size=self.n+26);o[-2:]=-rng.random(2)
                x=solve(o,self.sys);dual=self.dual(x)
            else:
                dual=rng.random(18)**3;dual[-2:]=rng.random(2);dual/=sum(dual)
            best=-1
            for j in range(9):
                x=solve(self.obj(dual),self.sys)
                d=self.dual(x)
                z=self.obj(d)@x
                if z<=best+1e-8:break
                best=z;dual=d
            if best>1e-7:
                bad+=1
                if bad<=3 or best>peak+1e-7:
                    print('failure',i,best)
                    self.show(x,d)
                peak=max(best,peak)
            if (i+1)%100==0 or i+1==steps:
                print('COLOR_PROBE',i+1,bad,peak,round(time.time()-st,2),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',choices=['union','group','all','small','avoid'],default='union')
    p.add_argument('-n',type=int,default=100)
    p.add_argument('--seed',type=int,default=29473)
    a=p.parse_args()
    Test(a.mode).run(a.n,a.seed)
