"""Exact verification of tensor-compatible Schur corrections for binary references.
Large blocks use numerical proposals for integer congruences. No tolerance is used.
"""
from itertools import product,combinations_with_replacement
from collections import defaultdict,Counter
from math import factorial,lcm
from pathlib import Path
import json
from flint import fmpz_mat

def words(n,d):
    return list(product(range(d),repeat=n))

def psd(X,nullity,kernels=()):
    assert X==X.transpose()
    if X.nrows()>100:
        # Prove positivity on the orthogonal complement of disjoint
        # all-ones kernel vectors by an integer congruence.
        import numpy as np
        n=X.nrows()
        assert len(kernels)==nullity and all(len(v) for v in kernels)
        assert len(set().union(*kernels))==sum(map(len,kernels))
        W=X
        scale=max(int(X[i,i]) for i in range(n))
        assert scale>0
        if kernels:
            H=fmpz_mat([[int(i in v) for i in range(n)] for v in kernels])
            assert (H*X).is_zero()
            W=X+scale*(H.transpose()*H)
        # Only a proposal for a congruence. All subsequent tests use integers.
        A=np.array(W.tolist(),dtype=float)/scale
        L=np.linalg.cholesky(A)
        U=fmpz_mat(np.rint(2**32*np.linalg.inv(L)).astype(np.int64).tolist())
        G=U*W*U.transpose()
        assert G==G.transpose()
        for i in range(n):
            assert 2*G[i,i]>sum(abs(G[i,j]) for j in range(n))
        return
    # det(z I + X) has nonnegative coefficients exactly when X is PSD.
    # Symmetry gives real roots, and the multiplicity at 0 is the nullity.
    poly=list((-X).charpoly())
    assert all(v>=0 for v in poly)
    assert next(i for i,v in enumerate(poly) if v)==nullity

def prod_entry(x,y,z,t):
    a=1
    for i,j,k,l in zip(x,y,z,t):
        a*=2*int(i==k and j==l)-int(i==l and j==k)
        if not a:return 0
    return a

class Block:
    def __init__(self,n,h):
        self.n=n;self.h=h
        self.bin=words(n,2);self.tri=words(n,3)
        self.p={x for x in self.bin if sum(x)==h}
        self.m=len(self.p)
        self.groups=defaultdict(list)
        self.inp={}
        for t in self.tri:
            key=(tuple(i for i,j in enumerate(t) if j==2),t.count(1))
            self.inp[t]=key,len(self.groups[key])
            self.groups[key].append(t)
        self.rows=defaultdict(list);self.lookup={}
        self.test=defaultdict(list)
        self.D={k:[[0]*len(y) for _ in y] for k,y in self.groups.items()}
        for x,y in product(self.tri,repeat=2):
            w=tuple(int(i==2)+int(j==2) for i,j in zip(x,y))
            if any(w) and tuple(sorted(w))==w:
                self.test[w,x.count(1)+y.count(1)].append((x,y))
            # Row of 2^n MV. Given the reference word a, each site
            # fixes at most one compatible input column symbol t_i.
            b={};key=None
            for a in self.p:
                v=1;t=[]
                for i,j,k in zip(x,y,a):
                    if i==j:
                        v*=2*int(i==k)-1;t.append(k)
                    elif i==k:
                        v*=2;t.append(j)
                    else:
                        v=0;break
                if not v:continue
                q,l=self.inp[tuple(t)]
                if key is None:key=q
                assert key==q
                b[l]=b.get(l,0)+v
            if key is None:continue
            row=[b.get(i,0) for i in range(len(self.groups[key]))]
            if x in self.p:
                q,l=self.inp[y];assert q==key
                self.D[key][l]=[z+v for z,v in zip(self.D[key][l],row)]
            self.lookup[x,y]=(key,len(self.rows[key]))
            self.rows[key].append(row)
        self.R={};self.den=1
        for k,v in self.D.items():
            D=fmpz_mat(v)
            psd(D,0)
            B,e=D.inv().numer_denom()
            U=fmpz_mat(self.rows[k])
            assert e>0
            self.R[k]=((U*B*U.transpose()).tolist(),int(e))
            self.den=lcm(self.den,int(e))
        self.corrections={}
    def load(self,r):
        if r<0:return self.left(-r)
        n=self.n;k=n-r
        path=Path(__file__).with_name('mix-%d%d%d.json'%(n,self.h,r))
        data=json.loads(path.read_text(encoding='ascii'))
        assert (data['n'],data['h'],data['r'])==(n,self.h,r)
        d=data['den'];assert type(d) is int and d>0
        idx=list(product(self.bin,words(k,2)))
        self.index={v:i for i,v in enumerate(idx)}
        m=self.m;A=data['values'];N=len(idx)
        assert len(A)==N and all(len(a)==N and all(type(v) is int for v in a) for a in A)
        # Remove the row reference. Q=mI-pp^T.
        Q=fmpz_mat([[(m*int(x==z)-int(x in self.p and z in self.p))*int(y==t)
                     for z,t in idx] for x,y in idx])
        C=Q*fmpz_mat(A)*Q
        assert C==C.transpose()
        den=m*m*d
        rows=C.tolist()
        lab=defaultdict(list)
        for i,(x,y) in enumerate(idx):
            lab[sum(x)-sum(y)].append(i)
        # The simultaneous permutations preserving the designated sites
        # are generated by these adjacent transpositions.
        for j in range(n-1):
            if j==k-1:continue
            def sw(t):return t[:j]+t[j:j+2][::-1]+t[j+2:] if j<len(t) else t
            p=[self.index[sw(x),sw(y)] for x,y in idx]
            assert all(rows[i][l]==rows[p[i]][p[l]] for i in range(N) for l in range(N))
        for i,(x,y) in enumerate(idx):
            assert all(not v or sum(idx[j][0])-sum(idx[j][1])==sum(x)-sum(y) for j,v in enumerate(rows[i]))
        for b,J in lab.items():
            null=sum(1 for y in words(k,2) if self.h-sum(y)==b)
            ker=[[l for l,i in enumerate(J) if idx[i][0] in self.p and idx[i][1]==y]
                 for y in words(k,2) if self.h-sum(y)==b]
            psd(fmpz_mat([[rows[i][j] for j in J] for i in J]),null,ker)
        self.corrections[r]=(self.index,rows,den)
        self.den=lcm(self.den,den)
        print('  S',r,'size',N,'rank',N-2**k,'nonzero',sum(bool(v) for a in rows for v in a),flush=True)
    def left(self,r):
        n=self.n;k=n-r
        path=Path(__file__).with_name('mix-%d%d%dL.json'%(n,self.h,r))
        data=json.loads(path.read_text(encoding='ascii'))
        assert (data['n'],data['h'],data['r'])==(n,self.h,r)
        den=data['den'];assert type(den) is int and den>0
        idx=list(product(words(k,2),self.bin))
        pos={v:i for i,v in enumerate(idx)}
        rows=data['values'];N=len(idx)
        assert len(rows)==N and all(len(a)==N and all(type(v) is int for v in a) for a in rows)
        lab=defaultdict(list)
        for i,(x,y) in enumerate(idx):
            lab[sum(x)-sum(y)].append(i)
            assert all(not v or sum(idx[j][0])-sum(idx[j][1])==sum(x)-sum(y) for j,v in enumerate(rows[i]))
        for j in range(n-1):
            if j==k-1:continue
            def sw(t):return t[:j]+t[j:j+2][::-1]+t[j+2:] if j<len(t) else t
            p=[pos[sw(x),sw(y)] for x,y in idx]
            assert all(rows[i][l]==rows[p[i]][p[l]] for i in range(N) for l in range(N))
        for J in lab.values():
            psd(fmpz_mat([[rows[i][j] for j in J] for i in J]),0)
        self.corrections[-r]=(pos,rows,den)
        self.den=lcm(self.den,den)
        print('  left S',r,'size',N,'rank',N,'nonzero',sum(bool(v) for a in rows for v in a),flush=True)
    def eval(self,margin):
        n=self.n;m=self.m
        L=lcm(self.den,m*margin)
        blocks=0;largest=0;dim=0;ker=0
        for (w,c),basis in sorted(self.test.items()):
            M=[];N=[]
            r=w.count(1)
            corr=self.corrections.get(r) if 2 not in w else None
            left=self.corrections.get(-r) if 2 not in w else None
            for x,y in basis:
                U=[];V=[]
                for z,t in basis:
                    a=prod_entry(x,y,z,t)*L
                    # Schur term 2^n R^Gamma.
                    b=0
                    if (x,t) in self.lookup and (z,y) in self.lookup:
                        g,i=self.lookup[x,t];h,j=self.lookup[z,y]
                        if g==h:
                            mat,d=self.R[g]
                            b=mat[i][j]*(L//d)
                    if corr and 2 not in x and 2 not in z:
                        assert y[-r:]==t[-r:]==(2,)*r
                        idx,S,d=corr
                        b+=S[idx[x,t[:-r]]][idx[z,y[:-r]]]*(L//d)*2**n
                    if left and 2 not in y and 2 not in t:
                        assert x[-r:]==z[-r:]==(2,)*r
                        idx,S,d=left
                        b+=S[idx[x[:-r],t]][idx[z[:-r],y]]*(L//d)*2**n
                    # An explicit margin on the orthogonal complement of
                    # p tensor column for the minus sign. Full for plus.
                    diag=int(x==z and y==t)
                    proj=m*diag-int(x in self.p and z in self.p and y==t)
                    U.append(a-b-proj*(L//(m*margin))*2**n)
                    V.append(a+b-diag*(L//margin)*2**n)
                M.append(U);N.append(V)
            null=sum(1 for z in words(n-r,2) if sum(z)+self.h==c) if 2 not in w else 0
            G=defaultdict(list)
            for i,(x,y) in enumerate(basis):
                if x in self.p:G[y].append(i)
            psd(fmpz_mat(M),null,list(G.values()))
            psd(fmpz_mat(N),0)
            mult=factorial(n)
            for k in Counter(w).values():mult//=factorial(k)
            dim+=mult*len(basis);ker+=mult*null
            blocks+=1;largest=max(largest,len(basis))
        assert dim==9**n-4**n and ker==3**n-2**n
        print('  PSD passed',2*blocks,'blocks, max',largest,'mixed dimension',dim,
              'minus nullity',ker,'plus nullity 0, margin 1/%d'%margin,flush=True)

def verify(n,h,cor,margin=1000000):
    print('reference n',n,'weight',h,flush=True)
    T=Block(n,h)
    for r in cor:T.load(r)
    T.eval(margin)
if __name__=='__main__':
    assert __debug__
    verify(3,1,[],100)
    verify(4,1,[1],5000)
    verify(4,2,[1],2000)
    verify(5,1,[1,2],10000)
    verify(5,2,[1,-1,2],100000)
