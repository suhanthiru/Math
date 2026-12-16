"""Determinant check, with no floating point inputs. The score D is
traceless of norm one. The determinant of the 3 by 3 comparison after
clearing products is symmetric in the squared scores r_i.
"""
from sympy import *
r=symbols('x y z')
c=symbols('c')
g=[51-24*t for t in r]
w=[278-276*t for t in r]
B=ones(3,3)-eye(3)
A=eye(3)-20*diag(*[1/u for u in g])-20*B*diag(*[1/v for v in w])*B
def need(t):
    if not t:raise ArithmeticError('high outcome identity')
L0=diag(*g,*w)
V=eye(3).row_join(B)
p=(L0-20*V.T*V).det(method='domain-ge').expand()
q,r1,L=symmetrize(p,*r,formal=True)
need(r1==0)
u,v,h=[a for a,b in L]
z=expand(q.subs({u:1,v:Rational(1,4),h:c/54}))
need(z==99672064*c**2-3325955104*c+3456492800)
print('scaled determinant',z)
Q=A.subs({r[0]:0,r[1]:Rational(1,2),r[2]:Rational(1,2)})
det=[Q[:i,:i].det() for i in (1,2,3)]
print('leading minors at the reference',det)
need(all(h>0 for h in det))
need(z.subs(c,1)>0 and diff(z,c).subs(c,1)<0)
need((1-Rational(13,60))*Rational(21,25)+Rational(13,60)*(1+1/sqrt(3))<1)
print('PASS')
