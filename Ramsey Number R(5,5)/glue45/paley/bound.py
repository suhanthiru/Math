import sys,os,itertools,time
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../.solver')
import numpy as np
from scipy.optimize import linprog
from collections import Counter,defaultdict
from pathlib import Path

ALL=(1<<17)-1
G=[sum(1<<((i+j*j)%17) for j in range(1,9)) for i in range(17)]
B=[ALL^x^(1<<i) for i,x in enumerate(G)]
def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a
def reps():
    seen=set()
    perms=[[(a*a*i+b)%17 for i in range(17)] for a in range(1,9) for b in range(17)]
    for x in range(ALL+1):
        if x in seen:continue
        pts=list(bits(x))
        orbit={sum(1<<q[i] for i in pts) for q in perms}
        seen.update(orbit)
        yield x,len(orbit)
def profiles():
    out=set()
    for line in Path("../r35.txt").read_text().splitlines():
        n,*r=map(int,line.split())
        for u,s in enumerate(r):
            for c in itertools.combinations(bits(s),3):
                k=sum(1<<i for i in c)
                p=[0]*5
                for i in bits((1<<n)-1-k-(1<<u)):
                    if s>>i&1:
                        assert r[i]&k==0
                        p[0]+=1
                    else:p[1+(r[i]&k).bit_count()]+=1
                out.add(tuple(p))
    return sorted(out)

def profile(x,r):
    p=[0]*4
    for a,b in itertools.combinations(bits(x),2):
        if r[a]>>b&1:p[(x&r[a]&r[b]).bit_count()]+=1
    return np.array(p,dtype=int)
def hist(x):
    return profile(x,G),profile(x^ALL,B)
def price(marks,allow=3):
    options=[]
    for x,_ in marks:
        red,blue=hist(x)
        for kind in (0,1,2): # other private, K, L
            if kind==1 and sum(red[1:]):continue
            if kind==2 and sum(blue[1:]):continue
            if kind==0 and not 3<=x.bit_count()<=14:continue
            row=[int(kind==k) for k in range(3)]
            r,b=[0,*red],[0,*blue]
            if kind==1:r[0],r[1]=r[1],0
            if kind==2:b[0],b[1]=b[1],0
            options.append((x,kind,row+[0,0]+r+b))
    return options
def pilot():
    marks=list(reps());p=profiles()
    options=price(marks)
    print("representatives",len(marks),"columns",len(options),"anchored profiles",len(p))
    for k in range(2):
        for z in p:
            r=[0]*15
            r[3+k]=1
            r[5+k*5:10+k*5]=[-v for v in z]
            options.append((z,3+k,r))
    a=np.array([e[-1] for e in options]).T
    for b,k,l in [(17,3,6),(16,3,7),(17,0,9),(17,0,0)]:
        rhs=[b,k,l,68,68]+[0]*10
        for goal in (1,2,0):
            c=np.array([int(k==goal) for x,k,_ in options])
            cst=np.arange(len(rhs))!=goal
            q=linprog(-c,A_eq=a[cst],b_eq=np.array(rhs)[cst],bounds=(0,None))
            print((b,k,l),"max",goal,(-q.fun if q.success else q.message))
            if b==17 and k==3 and goal==2 and q.success:
                print([(x,y,round(v,2)) for v,(x,y,r) in zip(q.x,options) if v>1e-6])
if __name__=='__main__':pilot()
