"""Fast numerical search for a small one-root deficiency cut."""
from cap import *
import itertools as it
from fractions import Fraction
from math import gcd

def means(X,w,N=43,d=5,L=4):
    p=np.asarray([1,2,0]);q=np.asarray([2,0,1])
    m=N-1
    out={}
    V=np.tile(w[:,None],(1,3))*m/(12*w.sum())
    for t,Y in around(X):
        T=np.stack([t**j for j in range(d+1)],axis=2)
        u=T.reshape(-1,d+1)
        f=T[:,p].reshape(-1,d+1);g=T[:,q].reshape(-1,d+1)
        terms={}
        for row in definitions():
            s,a,M=row
            z=(s*t>=s*a).astype(float)
            H=V*(M-z-.5*(m-1)*(z[:,p]+z[:,q]))
            C=V*(m-1)*(M-z[:,p]-z[:,q]-(m-2)*z)
            terms[row]=(H,C)
        for k,Z in enumerate(sphere4(t[:,p],t[:,q],Y,L)):
            for row,(H,C) in terms.items():
                v=(H*(1-t*t)**k).ravel();r=(C*Z).ravel()
                Q=(u.T*v)@u+(f.T*r)@g
                key=(row,k)
                out[key]=out.get(key,0)+.5*(Q+Q.T)
    return out
def simple(M,eps=1e-5,scale=48):
    for k in range(1,len(M)+1):
        A=M[:k,:k]
        d,U=np.linalg.eigh(A)
        if d[0]>=-eps:continue
        v=U[:,0]/np.max(np.abs(U[:,0]))
        C=np.rint(np.arange(1,scale+1)[:,None]*v).astype(int)
        z=np.sum(C*(C@A),1)
        if z.min()<-eps:
            i=np.flatnonzero(z<-eps)[0]
            return k-1,tuple(map(int,C[i])),float(z[i])
        return k-1,tuple(np.round(v,4)),float(d[0])
def main(name):
    H=means(*read_table(name))
    print('table',name)
    for key,M in H.items():
        s=simple(M,scale=1500)
        if s:print(*key,*s)
if __name__=='__main__':
    for a in sys.argv[1:]:main(a)
