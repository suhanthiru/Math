"""Reconstruct the four-table example over the Eisenstein field and check NPT."""
import sympy as sp
import numpy as np
from cqc import info
from sympy import Matrix, Rational as Q, eye, diag
t=sp.I*sp.sqrt(3)
F=Matrix([[1,1,1],[1,(t-1)/2,(-1-t)/2],[1,(-1-t)/2,(t-1)/2]])
P=diag(1,0,0)
R=sp.ones(3)/3
w=Matrix([0,1,-1])
W=w*w.T/2
B=(eye(3)+W)/4+(P+R-4*eye(3)/3+2*W)/25
D=diag(1,-Q(47,100),-Q(53,100))
E=(F*D*F.H/3).expand()
m=Q(9,20)
d=Q(7,25)
r=Q(47,50)
Z=m*B+d*(D-r*E)/4
X=m*B+d*(E-r*D)/4
A=Matrix([[0,0,1],[0,0,0],[-1,0,0]])/12
M=Matrix.vstack(Matrix.hstack(B+Z,X+A),Matrix.hstack(X-A,B-Z)).expand()/2
assert M==M.H and M.trace()==1
Y=3000000*M
T=Y.copy()
T[:3,3:]=Y[3:,:3]
T[3:,:3]=Y[:3,3:]
c=[Y[:i,:i].det(method="domain-ge").expand() for i in range(1,7)]
l=T.det(method="domain-ge").expand()
assert min(c)>0 and l<0
print("leading minors",c,"partial transpose det",l)
assert c[-1]==51003176813367619557337537420000
assert l==-70011836344720431847162462580000
out=[]
for U,q,matched,crossed in [(eye(3),1,Z,X),(F,3,X,Z)]:
    def read(A):return (U.H*A*U/q).expand().diagonal()
    p=read(B)
    y=[(a-m*b)/b for a,b in zip(read(matched),p)]
    u=[(a-m*b)/b for a,b in zip(read(crossed),p)]
    assert list(p)==[Q(1,4),Q(3,8),Q(3,8)]
    assert y==[d,-2*d*Q(47,300),-2*d*Q(53,300)]
    assert u==[-a*r for a in y]
    v=sum(a*a*b for a,b in zip(y,p))
    out.append(v)
    assert v>0
    print("weights",p,"deviations",y,u,"variance",v)
assert out[0]==out[1] and r*r>Q(".86")
phi=(sp.sqrt(3)*r-1)**2/2-Q(".21359317481778")*r**2
print("certified gap lower bound",float(phi*out[0]/2))
assert phi*out[0]/2>Q(".00011")
print("floating cross-check",info(np.array(M,dtype=complex)))
