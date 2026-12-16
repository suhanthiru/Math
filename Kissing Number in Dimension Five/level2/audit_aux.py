"""Small exact cross-check of the native Q119 evaluator.

Every entry for two weighted, asymmetric, dyadic 4-tuples is recalculated
with fractions, explicit Gegenbauer coefficients and Gram determinants.
"""
from auxiliary import *
from math import factorial as fac,prod,comb
from functools import lru_cache

@lru_cache(None)
def zonal(d,k,x,r=1):
    # Solid normalized Gegenbauer in R^d with squared length product r.
    a=Q(d-2,2)
    return sum((-1)**j*prod(a+i for i in range(k-j))*(2*x)**(k-2*j)*r**j
               / (Q(fac(j)*fac(k-2*j))*comb(d+k-3,k))
               for j in range(k//2+1))

def reference(X,w,N,specs,fs,nc):
    edges=list(it.combinations(range(4),2))
    V=[0]*nc
    for row,z in zip(X,w):
        z=Q(float(z))
        G=[[Q(1)]*4 for _ in range(4)]
        for t,(i,j) in zip(row,edges):
            G[i][j]=G[j][i]=Q(float(t))
        for i,j in edges:
            t=G[i][j]
            a,b=[p for p in range(4) if p not in (i,j)]
            def minor(p,q):
                # 3x3 determinant in the original coordinates
                f=(i,j,p);g=(i,j,q)
                def cycle(q):
                    return sum(prod(G[f[h]][q[(h+shift)%3]] for h in range(3)) for shift in range(3))
                return cycle(g)-cycle(tuple(reversed(g)))
            u,v,h=minor(a,a),minor(b,b),minor(a,b)
            weights=(1,1+t,1-2*t,(1+t)*(1-2*t))
            for row in specs:
                full,k,mode,s,n0,n,start,idx=map(int,row)
                p=fs[start:start+n].tolist()
                # Compare the power-basis vectors for each of the four indices.
                def values(root):
                    vals=[]
                    for q,d,e in p:
                        if d<0:f={i:1,j:s}.get(root,0)
                        elif root in (i,j):f=0
                        else:
                            r,l=G[i][root],G[j][root]
                            f=r**d*l**e
                            if d!=e:f+=s*r**e*l**d
                        vals.append(f*t**q)
                    return vals
                T=[values(hh) for hh in range(4)]
                # Reconstruct the 4x4 pairings by actual set union size.
                Y=[[0]*4 for _ in range(4)]
                for g,h0 in it.product(range(4),repeat=2):
                    if full:
                        F=zonal(5,k,G[g][h0])
                    elif g==h0==a:F=u**k
                    elif g==h0==b:F=v**k
                    elif {g,h0}=={a,b}:F=zonal(3,k,h,u*v)
                    else:continue
                    m=len({i,j,g,h0})
                    Y[g][h0]=F*z*weights[mode]/comb(N-m,4-m)
                R=[[sum(Y[f][l]*T[l][o] for l in range(4)) for o in range(n)] for f in range(4)]
                for j1,j2 in it.combinations_with_replacement(range(n),2):
                    V[idx]+=sum(T[f][j1]*R[f][j2] for f in range(4))
                    idx+=1
    return V
def main(d):
    # Valid strictly diagonally dominant and a rank deficient example.
    X=np.array([(-7.,3.,-1.,5.,4.,-2.),(-32.,8.,-6.,-8.,6.,4.)])/32
    w=np.array([13./128,91./32])
    N=43
    P=prepare(X,w,N)
    specs,fs,nc=describe(d,d)
    got=evaluate(P,N,specs,fs,nc,1)
    want=reference(X,w,N,specs,fs,nc)
    errors=[abs(a-b*ONE/(1<<(SHIFT+4))) for a,b in zip(got,want)]
    print('entries',len(want),'nonzero',sum(bool(a) for a in want),
          'max error in ulps',float(max(errors)),flush=True)
    demand(max(errors)<6*len(w)*(1<<36),'fixed-point error')
    print('PASS full rational comparison at total degree',d)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 9)
