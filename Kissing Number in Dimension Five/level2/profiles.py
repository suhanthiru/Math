"""Distribution of the negative-cap neighbour histogram, visible up to triples.
All thresholds are integer multiples of 1/256.  Each observation contains a
root x and three other labels sampled without replacement from its N-1 neighbours.

On profiles of size <=3 the binomial moments are triangular. We eliminate
these variables by binomial inversion. Masses of feasible 4 and 5 profiles
remain as auxiliary nonnegative variables. See starcheck.py for exact replay.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb,prod
from pathlib import Path
import sys,math
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog

EDGES=list(combinations(range(4),2))
STAR=np.array([[i for i,pair in enumerate(EDGES) if v in pair] for v in range(4)])
LEVELS=[182,188,192,196,199,203,210,216,222,232,246]

def admissible(q,L):
    if len(q)>5:return False
    a=[L[j] for j in q]
    k=len(q)
    return 2*((k+1)*sum(t*t for t in a)-sum(a)**2)<=(k+1)*256**2

def main_list(L=LEVELS):
    if not (L==sorted(set(L)) and 181<L[0] and L[-1]<=256):raise ValueError(L)
    return [T for j in range(6) for T in combinations_with_replacement(range(len(L)),j)
            if admissible(T,L)]
def embed(m,sub):
    c=Counter(m)
    return prod(comb(c[i],b) for i,b in Counter(sub).items())
def seen(X,L,N,small):
    """Return unnormalised integer moments. Divide by 12 to average over roots."""
    u=np.searchsorted(np.asarray(L),-256*X,side='right')
    ind=np.arange(len(X))
    K=len(L)+1
    lookup=np.full(K**3,-1,np.int32)
    def tag(m):return sum((j+1)*K**k for k,j in enumerate(m))
    for j,m in enumerate(small):lookup[tag(m)]=j
    A=np.zeros((len(X),len(small)),np.int32)
    A[:,0]=12
    for J in STAR:
        top=np.sort(u[:,J],axis=1)
        for r in (1,2,3):
            weight=3*comb(N-1,r)//comb(3,r)
            for positions in combinations(range(3),r):
                key=sum(top[:,p]*K**l for l,p in enumerate(positions))
                ids=lookup[key]
                ok=top[:,positions[0]]>0
                if np.any(ok&(ids<0)):
                    raise ValueError(('incompatible star in support',top[ok&(ids<0)][:3]))
                A[ind[ok],ids[ok]]+=weight
    return A

def invert(small,large):
    where={v:i for i,v in enumerate(small)}
    U=np.zeros((len(small)+len(large),len(small)),np.int32)
    for i,q in enumerate(small+large):
        for j in range(min(3,len(q))+1):
            weight=((-1)**(len(q)-j) if len(q)<=3 else (-1)**(4-j)*comb(len(q)-j-1,3-j))
            for mask in combinations(q,j):
                U[i,where[mask]]+=weight
    return U[:len(small)],U[len(small):]

def analysis(X,w,L=LEVELS,N=43):
    allq=main_list(L)
    small=[q for q in allq if len(q)<4]
    A=seen(X,L,N,small)
    active=[q for q,k in zip(small,A.max(axis=0)) if k>0]
    present=set(active)
    large=[q for q in allq if len(q)>3 and all(r in present for r in combinations(q,3))]
    A=A[:,[q in present for q in small]]
    U,B=invert(active,large)
    H=np.zeros_like(A)
    # Binomial inversion is sparse. Transpose once for column operations.
    H[:]=csr_matrix(U.T).dot(A.T).T
    if not np.all(H.sum(axis=1)==12):raise ArithmeticError('profile total')
    if len(B) and not np.all(B.sum(axis=1)==-1):raise ArithmeticError('large profile total')
    mu=(w@A)/(12*w.sum())
    nu=mu@U
    print('bins',len(L),'all profiles',dict(Counter(map(len,allq))),'retained',len(active),len(large),
          'min truncated probability',np.min(nu),'negative',sum(nu<0),flush=True)
    return active,large,H,B,mu,nu

def separation(X,w,L=LEVELS,N=43):
    small,large,H,B,mu,nu=analysis(X,w,L,N)
    # Find a nonnegative coefficient vector y with B@y <= 0.
    # Every compatible moment profile must then satisfy nu@y >= 0.
    res=linprog(nu,A_ub=csr_matrix(B),b_ub=np.zeros(len(B)),bounds=(0,1),method='highs')
    if not res.success:raise RuntimeError(res.message)
    print('support-only separation',res.fun,'nontrivial coefficients',sum(res.x>1.e-6),flush=True)
    # For a transferable inequality, use all possible profiles.
    P=main_list(L)
    C=np.zeros((len(P),len(small)))
    idx={s:k for k,s in enumerate(small)}
    for i,q in enumerate(P):
        for j in range(min(len(q),3)+1):
            for r in combinations(q,j):
                if r in idx:C[i,idx[r]]+=1
    r=linprog(mu,A_ub=-csr_matrix(C),b_ub=np.zeros(len(P)),bounds=(-1,1),method='highs')
    if not r.success:raise RuntimeError(r.message)
    print('universal separation',r.fun,'dual support',sum(abs(r.x)>1.e-7),flush=True)
    return r.fun,[(k,x) for k,x in zip(small,r.x) if abs(x)>1.e-7]

def prep(X,v,N,levels,tot):
    small,large,H,B,mu,nu=analysis(X,v,levels,N)
    # Per-profile scaling from initially observed binomial moments.
    den=np.maximum(np.clip(mu*.05,.0002,1.),2*abs(nu))
    imap=dict(zip(small,mu))
    cap=np.array([min(imap[j]/embed(q,j) for j in set(combinations(q,3))) for q in large])
    scale=np.clip(cap*.025,5.e-8,.01)
    return H/(12*tot*den),B*scale[:,None]/den,scale,large

def source(fn):
    with np.load(fn,allow_pickle=False) as f:
        x=f['x4'];w=f['w'][-len(x):]
    return x,w
if __name__=='__main__':
    f=sys.argv[1]
    L=list(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else LEVELS
    val,idx=separation(*source(f),L)
    print('first terms',idx[:10])
