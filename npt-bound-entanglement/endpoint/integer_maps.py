"""Additional conditional PSD blocks on the four-color ratio bound."""
from integer_ratio import *
from itertools import combinations


def lists_cond(pos):
    groups={}
    for u in words:
        if pos==2 and u[0]>u[1]:continue
        a,b=charge(u[:2])
        i,j=charge(u[2:])
        if a>i:continue
        groups.setdefault((a-i,b-j),[]).append(u)
    out=[]
    for rows in groups.values():
        choices=sorted({w[pos] for w in rows})
        for pair in (combinations(choices,2) if len(choices)>1 else [tuple(choices)]):
            out.append([w for w in rows if w[pos] in pair])
    return out


@cache
def loc_cond(pos):
    V=np.zeros((6,27,27),dtype=np.int64)
    for i,p in enumerate(P):
        for j,w in enumerate(digits):V[i,j,d[tuple(w[x] for x in p)]]=1
    G=V.reshape(6,-1)@V.reshape(6,-1).T
    A=np.array([[{27:7,9:-3,3:2}[a] for a in row] for row in G],dtype=np.int64)
    assert np.array_equal(G@A,120*np.eye(6,dtype=np.int64))
    U=V.transpose(0,2,1).reshape((6,)+(3,)*6).swapaxes(3,6)
    X=np.moveaxis(U,(pos+1,pos+4),(-2,-1))
    X=10000*X.trace(axis1=-2,axis2=-1)[...,None,None]*np.eye(3,dtype=np.int64)-4979*X
    U=np.moveaxis(X,(-2,-1),(pos+1,pos+4)).reshape(6,27,27)
    J=frames(1)[2]
    Y=(((J.T@U)@J).reshape(6,-1).T@A).astype(object)
    T=reduce(np.kron,[Y]*4).reshape([2]*8+[-1]).transpose(0,2,4,6,1,3,5,7,8).reshape(256,-1)
    B=np.zeros((len(S),256),dtype=object)
    np.add.at(B,full,T.T)
    return flint.fmpz_mat(B.tolist())


def check(file,r):
    start=time.perf_counter()
    ix=reduce_equal()
    one=ix[place[(0,0,0),(0,0,0)],0]
    assert one
    with np.load(file,allow_pickle=False) as z:
        bits=int(z['bits'])
        assert z['bits'].dtype.kind=='i' and 0<bits<256
        den=(1<<(2*bits))*(120*10000)**4
        gram=[0]*427
        total=0
        for name in z.files:
            if name in ('bits','B2'):continue
            if name.startswith('B3'):
                c=1
                pos=int(name[2])
                assert pos in [0,2]
                rows=lists_cond(pos)[int(name[3:])]
                assert len(set(u[pos] for u in rows))<=2
                V=loc_cond(pos);n=16
                scale=1
                total+=1
            else:
                assert name.startswith('B') and len(name)==7
                c,h,*a=map(int,name[1:])
                assert c in (0,1) and all(i in (0,1,2) for i in a)
                rows=lists(c)[h]
                V,n=coeffs(c,tuple(a))
                scale=10000**4
            A=readblock(name,z)
            assert A.nrows()==len(rows)*n
            for i,u in enumerate(rows):
                for j,v in enumerate(rows):
                    if j<i:continue
                    a=u[:3-c]+v[3-c:]
                    b=v[:3-c]+u[3-c:]
                    entry=ix[place[a,b]]
                    w=flint.fmpz_mat(n*n,1,[A[i*n+l,j*n+m] for l in range(n) for m in range(n)])
                    k=scale*(1 if i==j else 2)
                    for l,s in zip(entry,(V*w).entries()):gram[l]+=k*int(s)
        T=readblock('B2',z)
        assert T.nrows()==2
        val=objective([[int(T[i,j]) for j in (0,1)] for i in (0,1)],4979,10000,ix)
        q=objective([[r.denominator**2,r.denominator*r.numerator],
                     [r.denominator*r.numerator,r.numerator**2]],1,2,ix)
        terms=[F(w,16*r.denominator**2)-F(v+120**4*j,den) for w,v,j in zip(q,gram,val)]
    center=terms[one]
    loss=sum(abs(v) for j,v in enumerate(terms) if j not in (0,one))
    print('mapped tests',total,'ratio',r,'constant',float(center),'error',float(loss),
          'bound',float(center-loss),'seconds',round(time.perf_counter()-start,3),flush=True)
    print('exact',center-loss,flush=True)
    return center-loss


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    assert check(Path(sys.argv[1]),F(sys.argv[2]))>0
