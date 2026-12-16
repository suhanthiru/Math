"""Exploratory LP for the conference branch. Uses unlabelled edge links and opposite K4s."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,permutations
import sys,os
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../../.solver')
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from math import comb

def bits(x):
    while x:
        y=x&-x
        yield y.bit_length()-1
        x^=y
def sets(v,k):return [sum(1<<i for i in a) for a in combinations(v,k)]
def edges(g):
    return [(i,j) for i in range(len(g)) for j in range(i) if g[i]>>j&1]
def independent(g,S):
    return all(g[i]&S==0 for i in bits(S))
def clique(g,S):
    return all((g[i]|(1<<i))&S==S for i in bits(S))

@lru_cache(None)
def small(n):
    out=[];seen=set()
    ed=list(combinations(range(n),2))
    th=sets(range(n),4);f=sets(range(n),5)
    pis=list(permutations(range(n)))
    for w in range(1<<len(ed)):
        if w in seen:continue
        g=[0]*n
        for k in bits(w):
            i,j=ed[k]
            g[i]|=1<<j;g[j]|=1<<i
        for p in pis:
            seen.add(sum(((g[p[i]]>>p[j])&1)<<k for k,(i,j) in enumerate(ed)))
        if any(clique(g,s) for s in th) or any(independent(g,s) for s in f):continue
        out.append(tuple(g))
    return out

def cells(t):
    # t[j] counts red extensions of the face of the red K4 omitting j.
    # S is the subset of that K4 seen in blue.
    out={}
    for s in range(1,15):
        a=list(bits(s))
        if len(a)==1:k=t[a[0]]-1
        elif len(a)==2:k=10-sum(t[i] for i in a)
        else:k=sum(t[i] for i in a)-8
        if k<0:return None
        out[s]=k
    assert sum(out.values())+17-sum(t)==41
    return out
def links():
    for j,l in enumerate(open('../../r35.txt')):
        n,*c=map(int,l.split())
        if n==10:yield j,tuple(c)
def sortp(a,b):return (min(a,b),max(a,b))

class LP:
    def __init__(self):
        self.a=[];self.b=[];self.v=[];self.id={};self.entries=[]
    def row(self,name,b=0):
        if name not in self.id:
            self.id[name]=len(self.a);self.a.append(name);self.b.append(b)
        return self.id[name]
    def add(self,name,col):
        j=len(self.v);self.v.append(name)
        for eq,r in col.items():
            if r:self.entries.append((self.row(eq),j,r))
        return j
    def finish(self):
        i,j,v=zip(*self.entries)
        self.A=coo_matrix((v,(i,j)),shape=(len(self.a),len(self.v))).tocsc()
        self.b=np.array(self.b)
        print('size',self.A.shape,'nonzeros',self.A.nnz,flush=True)
    def solve(self,metric,sgn=1,show=False):
        c=np.array([sgn*metric(i) for i in self.v])
        out=linprog(c,A_eq=self.A,b_eq=self.b,bounds=(0,None),method='highs',options={'threads':1})
        if not out.success:print('inconclusive/infeasible',out.message,flush=True);return None
        print('value',out.fun*sgn,flush=True)
        from fractions import Fraction as Fr
        print('dual',[(a,str(Fr(float(x)).limit_denominator(100000))) for a,x in zip(self.a,out.eqlin.marginals) if abs(x)>1e-7][:18],flush=True)
        if show:
            freq=Counter()
            for i,x in zip(self.v,out.x):
                if x<1e-5:continue
                if i[0]=='c':freq[i[1:3]]+=x
                if i[0]=='k':freq[i[1]]+=x
            print('x',[(str(z),round(float(x),2)) for z,x in freq.most_common()],flush=True)
        return out
def setup(max2=2,minm=15,maxm=20,trim=0):
    o=LP();o.row('base',990)
    for j,g in links():
        p=[q.bit_count() for q in g];m=sum(p)//2;r=p.count(2)
        if min(p)<2 or r>max2 or not minm<=m<=maxm:continue
        if m==15 and min(p)!=3:continue
        v=Counter({'base':1})
        for a,b in edges(g):v[('faces',sortp(p[a],p[b]))]+=1
        for s in sets(range(10),4):
            if not independent(g,s):continue
            cnt=Counter((r0&s).bit_count() for i,r0 in enumerate(g) if not s>>i&1)
            assert not cnt[0]
            z=cnt[4]
            v['edge',z]+=1
            if trim:
                for k in range(1,4):v['mass',z,k]+=cnt[k]
        o.add(('c',m,r,j,p.count(4)),v)
    for t in combinations_with_replacement(range(2,5),4):
        a=cells(t)
        if not a:continue
        h=17-sum(t)
        assert 1<=h<=6
        for g in small(h):
            q=(t,g);d=[r.bit_count() for r in g]
            ep=[(i,j,(g[i]&g[j]).bit_count()) for i,j in edges(g)]
            key=Counter()
            for i,j in combinations(t,2):key['faces',sortp(i,j)]-=1
            for i,j,z in ep:key['edge',z]-=1
            if not trim:
                o.add(('k',t,g),key)
                continue
            for s,a0 in a.items():key[q,'cell',s]-=a0
            for i in range(h):
                key[q,'deg',i]-=18-d[i]
                for j in range(4):key[q,'uv',i,j]-=10-d[i]
                for j in range(i):key[q,'int',i,j]-=7-(g[i]>>j&1)-(g[i]&g[j]).bit_count()
            o.add(('k',t,g),key)
            triangles=[s for s in sets(range(h),3) if clique(g,s)]
            quads=[s for s in sets(range(h),4) if independent(g,s)]
            for b in range(1<<h):
                if any(b&s==s for s in triangles) or any(not b&s for s in quads):continue
                for s,num in a.items():
                    if not num:continue
                    v=Counter({(q,'cell',s):1})
                    for i in bits(b):
                        v[q,'deg',i]+=1
                        for j in bits(s):v[q,'uv',i,j]+=1
                        for j in bits(b&((1<<i)-1)):v[q,'int',i,j]+=1
                    for i,j,z in ep:
                        if (b>>i)&(b>>j)&1:v['mass',z,s.bit_count()]-=1
                    o.add(('a',q,s,b),v)
    o.finish()
    return o
if __name__=='__main__':
    lp=setup(*map(int,sys.argv[1:]))
    for k in (1,2,4):
        for sign in (1,-1):
            print('m' if k==1 else 't'+str(k),sign,end=' ',flush=True)
            sol=lp.solve(lambda i:i[k]/(6 if k==1 else 3) if i[0]=='c' else 0,sign,show=True)
            if sol is None:raise SystemExit
    if len(sys.argv)==1:
        for m in [16,17,18]:
            print('min',m)
            lp=setup(2,m,20)
            for z in [1,-1]:
                sol=lp.solve(lambda i:i[1]/6 if i[0]=='c' else 0,z,show=True)
                if sol is None:break
