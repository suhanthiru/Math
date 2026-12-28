"""Rational multiplier on first variations of a rank-two matrix."""
from integer_maps import *
from itertools import combinations_with_replacement


def alignment(ix,l,r,first=False):
    """Combine 50 independent test choices (dependencies allowed)."""
    A=[F(0)]*427
    B=[F(0)]*427
    z=0
    perm=(0,2,1)
    for a in range(4):
        for v in combinations_with_replacement(range(4),2):
            for i in [0,1]:
                if ((a,0,2+i),v+(2,)) not in place:continue
                for h in range(5):
                    p=((0,1,2),)*(4-h)+((1,0,2),)*h
                    for j in [0,1]:
                        M=ix[place[(a,j,2+i),v+(2+j,)]]
                        for J in product([0,1],repeat=4):
                            test=tuple(sorted(P.index(comp(u,perm) if bit else u) for bit,u in zip(J,p)))
                            A[M[position[test]]]+=l[z]*r**j*F(-1,2)**sum(J)
                            if i==j and not any(J):
                                B[M[position[test]]]+=l[z]*((-r if not i else 1) if first else r**i)
                    z+=1
    assert z==len(l)==50
    return A,B


def contract(data,ix):
    bits=int(data['bits'])
    assert data['bits'].dtype.kind=='i' and 0<bits<100
    den=(1<<(2*bits))*(120*10000)**4
    gram=[0]*427
    for name in data.files:
        if name in ('bits','B2','multipliers'):continue
        if name.startswith('B3'):
            c=1
            pos=int(name[2])
            assert pos in [0,2]
            rows=lists_cond(pos)[int(name[3:])]
            assert len(set(u[pos] for u in rows))<=2
            V=loc_cond(pos);n=16
            scale=1
        else:
            assert name.startswith('B') and len(name)==7
            c,h,*a=map(int,name[1:])
            assert c in (0,1) and all(i in (0,1,2) for i in a)
            rows=lists(c)[h]
            V,n=coeffs(c,tuple(a))
            scale=10000**4
        A=readblock(name,data)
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
    T=readblock('B2',data)
    assert T.nrows()==2
    val=objective([[int(T[i,j]) for j in (0,1)] for i in (0,1)],4979,10000,ix)
    return [F(v+120**4*j,den) for v,j in zip(gram,val)]


def verify_pair(files,interval,mu=F(0),first=False):
    ix=reduce_equal()
    unit=ix[place[(0,0,0),(0,0,0)],0]
    assert unit and len(files)==len(interval)==2 and 0<interval[0]<interval[1]<=1
    lower=lambda v:v[unit]-sum(abs(x) for j,x in enumerate(v) if j not in (0,unit))
    last=None
    for f,r in zip(files,interval):
        with np.load(f,allow_pickle=False) as z:
            h=int(z['bits'])
            assert z['multipliers'].dtype.kind=='i' and z['multipliers'].shape==(50,)
            w=[F(int(a),1<<(h+10)) for a in z['multipliers']]
            if last is not None:assert last==w
            last=w
            A,B=alignment(ix,w,r,first)
            G=contract(z,ix)
        J=alignment(ix,w,r,False)[1] if first else B
        a=lower([x-y-mu*b for x,y,b in zip(A,G,J)])
        b=lower(B)
        print('ratio',r,'A minus mu J',float(a),'B',float(b),flush=True)
        print('exact',a,b,flush=True)
        assert a>0 and b>0


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify_pair(sys.argv[1:3],list(map(F,sys.argv[3:5])),first='--first' in sys.argv)
