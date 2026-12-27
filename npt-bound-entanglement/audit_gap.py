"""Replay the stronger gap pencils without importing pairs.py or gap.py."""
from audit_pair import build, inverse, certify, b, c, one, zero, div, ROOT
from functools import reduce
from itertools import product
import json


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    D,m,r=build(3)
    E,n,t=build(2)
    a=[one,b,c]
    X=[[sum(a[v]*m(v*4,j,i,l) for v in range(3)) for l in range(9)]
       for i,j in product(range(9),repeat=2)]
    T=[[sum(a[v]*X[36*v+j][l] for v in range(3)) for l in range(9)] for j in range(9)]
    d,U=inverse(T)
    assert d==D
    Y=[[sum(row[i]*U[i][k] for i in range(9)) for k in range(9)] for row in X]
    tr={0:0,1:1,3:2,4:3}
    def entry(row,col,upper):
        i,j=divmod(row,9)
        k,l=divmod(col,9)
        P=E*D*m(k,j,i,l)
        K4=4*E*r(k,j,i,l)
        if all(z in tr for z in (k,j,i,l)):
            v=[tr[z] for z in (k,j,i,l)]
            K4+=D*(E*n(*v)-t(*v))
        if not upper:
            return 3*P+K4
        S=P-E*sum(q*h for q,h in zip(Y[row],X[col]))
        return 4*P-K4-c*c*S

    data=json.loads((ROOT/'gap.json').read_text())
    for name in ('gap_lower','gap_upper'):
        H=[[entry(i,j,name=='gap_upper') for j in range(81)] for i in range(81)]
        assert all(H[i][j]==H[j][i] for i,j in product(range(81),repeat=2))
        assert sorted(i for block in data[name] for i in block['indices'])==list(range(81))
        rank=0
        for block in data[name]:
            ids=block['indices']
            assert all(not H[i][j] for i in ids for j in range(81) if j not in ids)
            A=[[H[i][j] for j in ids] for i in ids]
            for z,_,_ in block['pivots']:
                A[z],A[0]=A[0],A[z]
                for row in A:
                    row[z],row[0]=row[0],row[z]
                pivot=A[0][0]
                assert pivot
                certify(pivot)
                rank+=1
                A=[[pivot*u-row[0]*v for u,v in zip(row[1:],A[0][1:])] for row in A[1:]]
                g=reduce(lambda u,v:u.gcd(v),(a for row in A for a in row if a),zero)
                if g:
                    # Common-factor cancellation is optional. Retain it in
                    # the matrix unless its sign is independently established.
                    try:
                        certify(g)
                    except AssertionError:
                        continue
                    else:
                        A=[[div(a,g) for a in row] for row in A]
            assert not any(val for row in A for val in row)
        print(name,'verified, rank',rank,flush=True)
        assert rank==(81 if name=='gap_lower' else 72)
    print('GAP AUDIT PASS')


if __name__=='__main__':
    check()
