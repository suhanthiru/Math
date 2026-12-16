"""Five factors in a row of T_p over F2. Class 249 after the row quotient.
All choices in trace coordinates. The points p=80 and p=84 represent rank
two and three, up to adding the lower two rows to the first.
"""
from rowext import *
from itertools import combinations
from rect import pack,unpack
def read249():
    seen=set()
    for row in Path('projected249.txt').read_text().splitlines():
        v=list(map(int,row.split()))
        s=list(zip(v[::3],v[1::3],v[2::3]))
        assert len(verify(s,span([1,2,4,80])))==14
        # Equal first factors are consecutive.
        a,b,c=zip(*s)
        doubles=[(j,j+1)for j in range(13)if a[j]==a[j+1]]
        for u,w in combinations(doubles,2):
            # The chosen triples depend only on the grouped tensor fibers.
            ids=u+w
            k=tuple(t for j,t in enumerate(s)if j not in ids)+tuple((a[i],pair(b[i],c[i])^pair(b[j],c[j]))for i,j in (u,w))
            if k not in seen or "--ungrouped" in sys.argv:
                seen.add(k)
                yield s,ids

def v3(a,d):return sum(d<<(3*i)for i in bits(a))
def alpha(s,ids,ct):
    B=[s[k][1]for k in ids]
    if len(basis(B))!=4:return
    ct['planes']+=1
    opt=[]
    for j in (0,2):
        use=[]
        for d in range(1,8):
            ls=[[v3(a,d)for a in range(1,8)if sum(dot(b,v3(a,d))<<i for i,b in enumerate(B))==1<<r]for r in [j,j+1]]
            for x,y in product(*ls):use.append((d,x,y))
        opt.append(use)
    for (d1,x,y),(d2,u,v)in product(*opt):
        if d1==d2:continue
        ct['dual']+=1
        F=[x,y,u,v]
        inside=[(a,d,v3(a,d))for a,d in product(range(1,8),repeat=2)if not any(dot(b,v3(a,d))for b in B)]
        if len(basis(t[2]for t in inside))!=5:continue
        ct['good']+=1
        yield F,[d1,d2],inside

def contract(m,f):
    s=0
    for j in bits(f):s^=(m>>(9*j))&511
    return s
def t0(p):
    return [target((1<<i)^((p>>i&1)*16))for i in range(3)]
def equation(s,ids,F,D,p):
    # r_i are the top rows of the original fourteen pairs.
    # For each repeated coarse A, the extra B is their sum.
    # If r* is the top row of that extra pair, then r_i+r*=a_i.
    # Write r*=h, r_i=h+a_i. The unknown columns y in C
    # affect only the fixed a_i part of these two products.
    b=[t[1]for t in s]; c=[t[2]for t in s]
    X=[pair(v,w)for u,v,w in s]
    aa=[sum(1<<i for i in range(3)if (t>>(3*i))&7)for t in F]
    vecs=[]
    for j in range(14):
        if j in ids:continue
        vecs.append((X[j],(j,)))
    for i,j in (ids[:2],ids[2:]):vecs.append((X[i]^X[j],(i,j)))
    assert len(vecs)==12
    def comp(m):
        return sum(pack(contract(m,f))<<(6*i)for i,f in enumerate(F))
    cols=[comp(m)<<(24*i)for i in range(3)for m,o in vecs]
    fixed=t0(p)
    for j,k in enumerate(ids):
        for i in bits(aa[j]):fixed[i]^=X[k]^pair(b[k],ed(D[j//2]))
    for h in (0,2):
        for j in range(6):
            z=unpack(1<<j)
            cols.append(sum((comp(pair(b[ids[h]],z)*(aa[h]>>i&1)^pair(b[ids[h+1]],z)*(aa[h+1]>>i&1))<<(24*i))for i in range(3)))
    rhs=sum(comp(m)<<(24*i)for i,m in enumerate(fixed))
    e,k=eliminator(cols);ans=solve(e,rhs)
    return ans,k,aa,vecs

def expand(s,ids,F,D,p,ans,aa,vecs):
    A,B,C=map(list,zip(*s))
    A=[a^(80 if a&16 else 0)for a in A]
    X=[0]*14
    for l,(_,source)in enumerate(vecs):
        row=sum(((ans>>(12*i+l))&1)<<i for i in range(3))
        for j in source:X[j]=row
    for l in range(2):
        i,j=ids[2*l:2*l+2]
        assert X[i]==X[j]and A[i]==A[j]
        X.append(X[i]); A.append(A[i]);B.append(B[i]^B[j])
        y=ed(D[l])^unpack((ans>>(36+6*l))&63)
        C.append(y);C[i]^=y;C[j]^=y
        X[i]^=aa[2*l];X[j]^=aa[2*l+1]
    top=t0(p)
    for a,b,c in zip(X,B,C):
        for j in bits(a):top[j]^=pair(b,c)
    assert all(not contract(m,f) for m in top for f in F)
    cols=[sum(((m>>(9*x))&511)<<(9*j)for j,m in enumerate(top))for x in range(9)]
    assert len(basis(cols))==5
    return [(a^x,b,c)for a,x,b,c in zip(A,X,B,C)],cols

def partial(cols,inside):
    simples=[]
    # The five-dimensional image maps bijectively onto its C0 projection.
    for a,d,x in inside:
        v=coordinates(cols,x)
        c=v>>(9*((a&-a).bit_length()-1))&511
        assert (tr(c)&7)==d
        if pair(a,c)==v:simples.append((a,c,v))
    if len(basis(t[2]for t in simples))!=5:return
    for terms in combinations(simples,5):
        e,n=eliminator([t for a,c,t in terms])
        if n:continue
        sols=[solve(e,x)for x in cols]
        assert None not in sols
        yield [(a,sum(((q>>i)&1)<<j for j,q in enumerate(sols)),c)for i,(a,c,t)in enumerate(terms)]

def all5(ct):
    for s,ids in read249():
        ct['cases']+=1
        for F,D,inside in alpha(s,ids,ct):
            for p in [80,84]:
                ans,k,aa,vec=equation(s,ids,F,D,p)
                if ans is None:continue
                ct['solved',p,len(k)]+=1
                for mask in span(k):
                    ct['outside',p]+=1
                    w,cols=expand(s,ids,F,D,p,ans^mask,aa,vec)
                    for j,t in enumerate(partial(cols,inside)):
                        if j==0:ct['feasible',p]+=1
                        full=w+t
                        ct['quotients',p]+=1
                        yield p,full
def main():
    ct=Counter()
    seen=set()
    for p,s in all5(ct):
        # A unique lift modulo p uses the zero bit at the 16 pivot.
        assert all((a&16)==0 for a,b,c in s)
        key=struct.pack('<64H',p,*(x for term in sorted(s)for x in term))
        if key not in seen:
            seen.add(key)
            ct['unique',p]+=1
        if ct['unique',p]<=1:assert len(verify(s,[p]))==21
    print(ct,flush=True)
    print('sorted',len(seen),sha256(b''.join(sorted(seen))).hexdigest(),flush=True)
    assert len(seen)==529
    assert sha256(b''.join(sorted(seen))).hexdigest()=='ee806b476d8b58f79d965f8868e8d12275a00b340081bd2812c15feb2a1440eb'
    if '--ungrouped'not in sys.argv:Path('projected5.bin').write_bytes(b''.join(sorted(seen)))
if __name__=='__main__':main()
