"""Full polynomial expansion for both intervals. Independent of the
discovery code. Exact algebra over Q[i], and characteristic polynomials.
"""
import sympy as sp
from pathlib import Path
import json
def need(x):
    if not x:raise ArithmeticError('uniform-law algebra failure')
def positive(A):
    need(A.is_symmetric() and all(a.is_Integer for a in A))
    need(all(x>0 for x in (-A).charpoly().all_coeffs()))
    return A.rows
def real(z):return (z+z.conjugate())/2
def col(x):return sp.Matrix(list(x))
def mat(a,b):
    return sp.Matrix([[a[0],b[2],b[1].conjugate()],
                      [b[2].conjugate(),a[1],b[0]],
                      [b[1],b[0].conjugate(),a[2]]])
def test(record,edge):
    a,s,t=map(col,[sp.symbols(o+'0:3',real=True) for o in 'ast'])
    z=sp.symbols('x y f0 f1 f2',real=True)
    c=s+sp.I*t;d=z[0]+sp.I*z[1];f=col(z[2:])
    S=mat(a,c);D=mat([0]*3,[d]*3);F=sp.diag(*f)
    H=S*(D+F)-(D+F)*S
    W=S*S
    q=col(W.diagonal())
    B=W[0,1]+W[1,2]+W[2,0]
    lhs=(H.H*H).trace()+sp.Rational(21,2)*(W*F*F).trace()-6*real((W*D*F).trace())
    V=[sp.Matrix(m) for m in record['blocks']]
    h=record['h']
    need(type(h) is int and h>0)
    need(len(record['mult'])==4 and all(type(k) is int for k in record['mult']))
    g,*l=record['mult']
    need(len(V)==(7 if edge else 9))
    print('case',edge,'orders',[positive(m) for m in V],'h',h)
    def qf(i,y):
        return (y.H*V[i]*y)[0]
    X=(d*a).col_join((d*c).conjugate()).col_join(sp.kronecker_product(c,f))
    if edge:X=X[:-1,:]
    Y=sp.Matrix(sp.kronecker_product(a,f))
    for i in ([5,2,1] if edge else [2,1]):Y.row_del(i)
    r0,r1=(d*c.conjugate()).as_real_imag()
    rhs=qf(0,X)+qf(1,r0.col_join(Y))+qf(2,r1)
    rhs+=g*real(d*d*B)+real(d.conjugate()*B)*(col(l).dot(f))
    norm=col([d])
    rhs+=(16*q[0]-11*W.trace())*(qf(3,norm)+qf(4,f[:1,:]))
    if edge:
        rhs+=(q[1]-3*q[2])*(qf(5,norm)+qf(6,f[:2,:]))
    else:
        rhs+=(q[1]-q[2])*(qf(5,norm)+qf(6,f))
        rhs+=(3*q[2]-q[1])*(qf(7,norm)+qf(8,f))
    args=[*a,*s,*t,*z]
    L=sp.Poly(sp.expand(h*lhs),*args,domain='QQ')
    R=sp.Poly(sp.expand(rhs),*args,domain='QQ')
    need(L==R)
    print('terms',len(L.terms()),'identity OK')
if __name__=='__main__':
    P=Path(__file__).resolve().parents[1]/'inputs/uniform-reverse.json'
    j=json.loads(P.read_text('ascii'))
    need(len(j['certs'])==2)
    for i,u in enumerate(j['certs']):test(u,i)
