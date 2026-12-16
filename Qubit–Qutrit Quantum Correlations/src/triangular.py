"""Discover a small Weyl decomposition for the qutrit plane inequality."""
import numpy as np
from itertools import product
from fractions import Fraction
from cqc import fourier
def features(w,x,y):
    W=np.exp(2j*np.pi/3);X=np.roll(np.eye(3),1,axis=0);Z=np.diag(W**np.arange(3))
    s=np.array([[np.vdot(w,(W**(i*j))*np.linalg.matrix_power(Z,i)@np.linalg.matrix_power(X,j)@w) for j in range(3)] for i in range(3)])
    D=x*Z+x.conjugate()*Z.conj().T;F=y*X+y.conjugate()*X.T
    m,n=np.vdot(w,D@w).real,np.vdot(w,F@w).real
    N=np.vdot(w,w).real
    A=np.trace(D@D+F@F).real;a=np.vdot(w,(D@D+F@F)@w).real
    c=np.vdot(D@w,F@w).real
    target=2*A*N*N+4*a*N-7*(m*m+n*n)+24*c*N-6*m*n
    def z(i,j):
        return np.array([x*s[(i+1)%3,j],x.conjugate()*s[i-1,j],y*s[i,(j+1)%3],y.conjugate()*s[i,j-1]])
    v=z(0,0)
    g0=abs(v[0]-v[1])**2+abs(v[2]-v[3])**2
    g1=g2=0
    for v in [z(1,0),z(0,1)[[2,3,0,1]]]:
        g1+=2*abs(v[0]-v[1]+1.5*(v[2]+v[3]))**2
        g2+=2*abs(v[2]-v[3])**2
    g3=np.zeros(4)
    for v in [z(1,1),z(1,-1)[[0,1,3,2]]]:
        a,b,c,d=v
        g3+=2*np.array([abs(a+c)**2,abs(b+d)**2,2*((a+c)*(b+d).conjugate()).real,abs(a-b-c+d)**2])
    return np.array([g0,g1,g2,*g3,target])
def main():
    rng=np.random.default_rng(12345)
    records=np.array([features(w[:3],*w[3:]) for w in rng.normal(size=(300,5))+1j*rng.normal(size=(300,5))])
    X,y=records[:,:-1],records[:,-1]
    a,r,d,s=np.linalg.lstsq(X,y,rcond=None)
    print(a,r,d,s)
    print([str(Fraction(float(t)).limit_denominator(10000)) for t in a])
    print(np.linalg.norm(X@a-y),np.linalg.svd(X)[2][-1])
if __name__=='__main__': main()
