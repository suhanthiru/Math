"""Explore a PSD constraint indexed by a distinguished ordered pair."""
import numpy as np
import itertools
from explore import data, chebvander

def forms(d):
    # (i,j,k) means T_i(root edge) T_j(first leg) T_k(second leg).
    terms = [(i,j,k) for i,j,k in itertools.product(range(d+1),repeat=3) if i+j+k<=d]
    n = len(terms)
    terms.sort(key=lambda q:(sum(q),q))
    B = np.zeros((n+d+1,n+d+1))
    for s in (2,3,4):
        points = np.array([(*u,z) for m,u,z in data['atoms'] if m==s],float)
        edges = list(itertools.combinations(range(s),2))
        z = points[:,-1] / data['Nnum']
        mats = [chebvander((4*col/2**data['Q']+1)/3,d) for col in points[:,:-1].T]
        def t(i,j):
            return mats[edges.index(tuple(sorted((i,j))))]
        for x,y in itertools.permutations(range(s),2):
            base = t(x,y)
            legs = [a for a in range(s) if a!=x and a!=y]
            if s==2:
                B[:d+1,:d+1] += base.T @ (z[:,None]*base)
                continue
            def extra(v):
                r,b = t(x,v),t(y,v)
                return np.array([base[:,i]*r[:,j]*b[:,k] for i,j,k in terms]).T
            a = extra(legs[0])
            if s==3:
                B[:d+1,d+1:] += base.T @ (z[:,None]*a)
                B[d+1:,:d+1] += a.T @ (z[:,None]*base)
                B[d+1:,d+1:] += a.T @ (z[:,None]*a)
            else:
                b = extra(legs[1])
                ab = a.T @ (z[:,None]*b)
                B[d+1:,d+1:] += ab + ab.T
    return B, [(i,) for i in range(d+1)] + terms

if __name__=='__main__':
    B,terms = forms(5)
    for d in range(6):
        ix = [i for i,q in enumerate(terms) if sum(q)<=d]
        A = B[np.ix_(ix,ix)]
        eig,vecs = np.linalg.eigh(A)
        print(d,eig[:5])
        if eig[0]<-1e-9:
            indices = ix.copy()
            while True:
                scores = [(np.linalg.eigvalsh(B[np.ix_(indices[:j]+indices[j+1:],indices[:j]+indices[j+1:])])[0],j) for j in range(len(indices))]
                val,k = min(scores)
                if val > -.0001:break
                del indices[k]
            M = B[np.ix_(indices,indices)]
            print([terms[i] for i in indices],M,np.linalg.eigh(M)[1][:,0])
            break

