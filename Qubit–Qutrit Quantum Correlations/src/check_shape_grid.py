"""Standard-library exact interpolation and symmetric pivot test."""
from check_wy_grid import psd
from check_grid import check,parts,vec,rot,mon,quadratic,field,cost,dot
from itertools import combinations_with_replacement
from pathlib import Path
import json,sys
def left(A,d):
    return [[(x*u,y*u) for x,y in r] for u,r in zip(d,A)]
def check_shape(path):
    z=json.loads(Path(path).read_text())
    h,G=z['denominator'],z['gram']
    check(type(h) is int and h>0,'denominator')
    check(len(G)==99 and all(len(r)==99 and all(type(v) is int for v in r) for r in G),'integers')
    X=[r[:60] for r in G[:60]]
    Y=[r[60:] for r in G[:60]]
    Z=[r[60:] for r in G[60:]]
    count=0
    f=[-17,3,17]
    e=[[1,0,0],[0,1,0],[1,1,0]]
    for t in combinations_with_replacement(range(9),4):
        a=[t.count(i) for i in range(9)]
        S=vec(a)
        T=rot(S) # six times the Fourier coordinates
        b=parts(T)
        check(T==vec(b),'coordinate rotation')
        y=[b[i]*b[j] for i in range(9) for j in range(max(i,3),9)]
        check(867*quadratic(Z,y,y)==560*h*cost(T,f,1,0),'Fourier')
        count+=1
        for d in e:
            x=mon(a,d)
            check(129*quadratic(X,x,x)==h*cost(S,d,86,471),'ordinary')
            count+=1
        for d in e[:2]:
            def cent(mat):
                U=mat(S,d)
                V=rot(mat(T,f),-1)
                return dot(S,S)*dot(U,V)-dot(S,U)*dot(S,V)
            w=cent(field)+2*cent(left)
            check(6*quadratic(Y,mon(a,d),y)==-h*w,'mixed')
            count+=1
    check(count==2970,'grid size')
    print('VERIFIED',count,'integer grid identities',flush=True)
    psd(G)
if __name__=='__main__':
    check_shape(sys.argv[1] if len(sys.argv)>1 else 'inputs/shape.json')
