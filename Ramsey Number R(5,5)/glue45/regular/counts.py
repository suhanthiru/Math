from collections import Counter,defaultdict
import os,sys
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../.solver')
import numpy as np
def small():
    for line in open('../r35.txt'):
        n,*r=map(int,line.split())
        if n==10:yield r

def matrix(r):
    return np.array([[(v>>i)&1 for i in range(len(r))]for v in r])
def ispsd(r,c):
    # Schur-complement principal subblock after peeling the anchor.
    n=len(r);A=matrix(r)
    d=A.sum(axis=1)
    if c:
        s=9-d;y=3.5-d
        H=11*np.eye(n)+3.5-A-A@A-np.outer(s,s)/11-np.outer(y,y)/5.5
    else:
        s=10-d;y=d-5.5
        H=11*np.eye(n)+4.5-A-A@A-np.outer(s,s)/10-np.outer(y,y)/5.5
    return bool(np.linalg.eigvalsh(H).min()>-1e-8)
def names():
    stat=defaultdict(Counter)
    for r in small():
        deg=[i.bit_count() for i in r]
        e=sum(deg)//2
        win=ispsd(r,True)
        stat[e][(min(deg),win)]+=1
    print("C ",[(i,dict(s)) for i,s in sorted(stat.items())])
    d=Counter();psd=Counter()
    for idx,line in enumerate(open('r44_11.g6','rb')):
        m=[ord0-63 for ord0 in line.strip()[1:]]
        e=sum(z.bit_count() for z in m)
        d[e]+=1
        if idx%100==0:
            a=[0]*11
            for j in range(1,11):
                for i in range(j):
                    k=j*(j-1)//2+i
                    if m[k//6]>>(5-k%6)&1:a[j]|=1<<i;a[i]|=1<<j
            if ispsd(a,False):psd[e]+=1
    print("D",sorted(d.items()),"PSD 1%",sorted(psd.items()))
if __name__=='__main__':names()
