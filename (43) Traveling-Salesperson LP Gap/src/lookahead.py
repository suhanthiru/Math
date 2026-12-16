"""Adversarial test for one-step lookahead in a binary hierarchy.
A witness of failure concerns an inductive invariant, not the TSP gap.
"""
from itertools import product
import os,argparse,random
os.environ['OMP_NUM_THREADS']=os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

# Physical incoming positions are (l00,l01,l10,l11,r00,r01,r10,r11).
# Each incoming edge has a side, a current group and a future tag.
def bits(q,n):
    return [(q>>i)&1 for i in range(n)]
def describe(x):
    l,r=x[:4],x[4:]
    t=sum(l)%2
    assert t==sum(r)%2
    i=sum(l[2:])%2;j=sum(r[2:])%2
    h=(l[1]+l[3])%2;k=(r[1]+r[3])%2
    z=(i^(1-t))+2*(j^(1-t))+4*h+8*k
    return t,z
def physical():
    return [bits(q,8) for q in range(256) if q.bit_count()%2==0]

def input_data(strong=False):
    B=physical(); n=len(B)
    h=np.eye(n+16+8+2)
    pp=h[:n];m=h[n:n+16];cap=h[n+16:n+24];d=h[-2:]
    tag=np.array([bits(v,4) for v in range(16)])
    y=tag.T@m
    P1,P0=sums=np.zeros((2,16,len(h)))
    states=[]
    for b,t in zip(B,pp):
        k,z=describe(b)
        sums[1-k,z]+=t
        states.append((k,z))
    A=[];rhs=[];E=[];eq=[]
    def lower(z,r):A.append(z);rhs.append(r)
    def same(z,r):E.append(z);eq.append(r)
    same(sum(pp),3);same(sum(m),4)
    lower(sum(P0),1)
    for t in range(2):
        side=cap[4*t:4*t+4]
        same(sum(side),4)
        same(side[2]+side[3]-y[t],0)
        diff=side[1]-side[3]+((2*tag[:,t]-1)*tag[:,2+t])@m
        lower(diff-d[t],0);lower(-diff-d[t],0)
    for j in range(8):
        lower(np.array(B)[:,j]@pp-cap[j],0)
    for z in range(2):
        disc=np.array([x[0]^x[1]^z for x in tag])@m
        lower(sum(p for p,(t,w) in zip(pp,states) if (w&1)^(w>>1&1)^(z*t))-disc,2)
    if strong:
        for i in range(1,128):
            lower(((np.array(B)@bits(i,8))%2)@pp,2)
    U=np.vstack((P1-m,P0,-sum(pp)/3,-sum(pp)/3,-2*sum(pp)/3-d[0],-2*sum(pp)/3-d[1]))
    return U,(np.array(A),np.array(rhs),np.array(E),np.array(eq))

def dual():
    h=np.eye(36)
    c=h[:16];d=h[16:32];w=h[32:]
    A=[]
    for i in range(4):
        for z in range(16):A.append(c[z]-c[z^(1<<i)]-w[i])
    for i in range(16):
        for j in range(i,16):A.append(d[i^j]-c[i]-c[j])
    return np.array(A),np.zeros(len(A)),np.array([sum(w),c[0]]),np.array([1,0])

def opt(o,sys):
    a,b,c,d=sys
    res=linprog(-o,A_ub=a,b_ub=b,A_eq=c,b_eq=d,method='highs-ds')
    if not res.success:raise ValueError(res)
    return res.x

def print_case(x,v):
    def seq(y):return str([(i,str(Fraction(a).limit_denominator(5000))) for i,a in enumerate(y) if a>1e-7])
    B=physical()
    print('p',[(b,str(Fraction(a).limit_denominator(5000))) for b,a in zip(B,x) if a>1e-7])
    print('m',seq(x[128:144]),'cap',seq(x[144:152]),'err',seq(x[152:]))
    print('c',seq(v[:16]),'d',seq(v[16:32]),'w',seq(v[32:]),flush=True)


def run(n,seed,strong):
    U,inputs=input_data(strong)
    costs=dual()
    rng=np.random.default_rng(seed)
    high=0;bad=0
    for k in range(n):
        if k%2:
            o=rng.normal(size=36)
            o[:16]-=.3;o[16:32]+=.3
            v=opt(o,costs)
        else:
            obj=rng.normal(size=154)
            obj[152:]=-rng.random(2)
            xv=opt(obj,inputs)
            v=opt(U@xv,costs)
        best=-100
        for j in range(10):
            x=opt(v@U,inputs)
            v=opt(U@x,costs)
            z=v@U@x
            if z<=best+1e-8:break
            best=z
        if best>1e-7:
            bad+=1
            if best>high+1e-7 or bad<=4:
                print('violation',k,best)
                print_case(x,v)
                high=max(high,best)
        if (k+1)%500==0:print('sampled',k+1,'failed',bad,'high',high,flush=True)
    print('LOOK',strong,n,bad,high,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=1000)
    p.add_argument('--seed',type=int,default=42355)
    p.add_argument('--strong',action='store_true')
    a=p.parse_args()
    run(a.n,a.seed,a.strong)
