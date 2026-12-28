"""Exact trace comparison for the mixed conditional wedge.
Use margin_three.py for the separate strict multiplier check.
"""
from wedge_three import *
from math import prod
from fractions import Fraction
import argparse


def representations(data,n):
    D=modules(data,n)
    dims3={'4':15,'31':15,'22':6,'211':3}
    dims2={'4':5,'31':3,'22':1}
    dim={k:(dims2 if n==2 else dims3)[k.split('_')[1]] for k in D}
    gram={k:J.T@J for k,J in D.items()}
    R={k:[] for k in D}
    for p in permutations(range(4)):
        tr=0
        for k,J in D.items():
            Y=J.reshape((n,)*4+(-1,)).transpose(tuple(p)+(4,)).reshape(J.shape)
            M=matrix(gram[k]).inv()*matrix(J.T@Y)
            assert all(x.q==1 for x in M.entries())
            A=np.array([int(x.p) for x in M.entries()],dtype=object).reshape(J.shape[1],-1)
            assert np.array_equal(J@A,Y)
            tr+=dim[k]*np.trace(A)
            R[k].append(A)
        # Literal permutation trace, computed by counting fixed words.
        fixed=sum(all(x[i]==x[p[i]] for i in range(4)) for x in product(range(n),repeat=4))
        assert fixed==tr
    return R,dim,gram


def weakpsd(H):
    assert np.array_equal(H,H.T)
    M=flint.fmpz_mat(*H.shape,list(map(int,H.ravel())))
    c=M.charpoly()
    return all((-1)**(len(H)-i)*c[i]>=0 for i in range(len(H)+1))


def ratio(M,N):
    from scipy.linalg import eigh
    A=M.astype(float)
    B=N.astype(float)
    d,U=eigh(A)
    I=d>max(d)*1.e-11
    V=U[:,I]/np.sqrt(d[I])
    assert np.linalg.norm(B-U[:,I]@(U[:,I].T@B))<1.e-6*np.linalg.norm(B)
    return 1./max(eigh(V.T@B@V,eigvals_only=True))


def verify(c,diagnose=False):
    data=load()
    S,d,g=representations(data,3)
    Q,e,h=representations(data,2)
    R={**S,**Q}
    dim={**d,**e}
    gram={**g,**h}
    perms=list(permutations(range(4)))
    alt={k:sum(sign(p)*B for p,B in zip(perms,V) if p[2]==2) for k,V in R.items()}
    sym={k:V[0]+V[perms.index((1,0,2,3))] for k,V in R.items()}
    same=[i for i,p in enumerate(perms) if p[3]==3]
    Z=defaultdict(list)
    types=[t for t in data['types'] if t['rows']==['a a a b']]
    assert len(types)==52
    exp=max(t['Zexp'] for t in types)
    for t in types:
        assert t['kind']=='src'
        names=t['modules']
        dims=[len(R[k][0]) for k in names]
        A=np.array(t['W'],dtype=object).reshape(dims+[-1])
        U=np.array(t['Znum'],dtype=object).reshape(t['r'],t['r'])*(1<<(exp-t['Zexp']))
        assert weakpsd(U)
        for p in G:
            label=tuple(names[i] for i in p)+tuple(names[3:])
            W=A.transpose(p+(3,4)).reshape((-1,t['r']))
            Z[label].append((W,U))
    n=0
    minrat=1.e20
    for xyz in combinations_with_replacement(S,3):
        if not any(np.any(alt[j]) for j in xyz):continue
        for q in Q:
            label=xyz+(q,)
            H=sum(tensor([R[l][i] for l in label]) for i in same)
            T=sum(tensor([alt[l] if i==j else sym[l] if j<3 else R[l][0]
                          for j,l in enumerate(label)]) for i in range(3))
            if not np.any(H@T@H):continue
            n+=1
            D=prod(dim[k] for k in label)
            A=tensor([gram[k] for k in label])
            assert np.array_equal(A@H,H.T@A) and np.array_equal(A@T,T.T@A)

            B=A@H
            M=sum((B@W)@U@(B@W).T for W,U in Z[label])
            L=M*(54**4*1023*24)
            N=(B@T@H)*(1024*6*D*(1<<exp))
            if diagnose:
                r=ratio(L,N)
                if r<minrat:
                    print('ratio',label,r,flush=True)
                    minrat=r
            assert weakpsd(L*c.denominator-N*c.numerator),label
    assert n==20
    print('success',n,'nonzero target tuples, exact constant',c,flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('c',nargs='?',default='1/882')
    p.add_argument('--diagnose',action='store_true')
    x=p.parse_args()
    verify(Fraction(x.c),x.diagnose)
