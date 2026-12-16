"""Example for the single large outcome criterion. Principal minors in
Z[sqrt(-3)] checked by permutations. The numerical gap is diagnostic.
"""
from itertools import permutations
from check_covariance import mul,plus,need,mat,mm,adj,diag,conj
from cqc import *
from controls import crossed
def minor(A,n):
    z=(0,0)
    for p in permutations(range(n)):
        sign=(-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        y=(sign,0)
        for i,j in enumerate(p):y=mul(y,A[i][j])
        z=plus(z,y)
    need(z[1]==0,'determinant must be real')
    return z[0]
def calc():
    d=[-2,1,1]
    U=mat(lambda i,j:[(2,0),(-1,1),(-1,-1)][(i*j)%3])
    F=mm(U,diag([-3,1,2]),adj(U))
    # Scale 2*rho by 256 * 3 * 3 = 2304.
    def get(i,j,w):
        k,s=divmod(i,3)
        l,t=divmod(j,3)
        u=1-2*k
        B=192*(1+int(s==t))+48*[[0,-1,1],[-1,0,0],[1,0,0]][s][t]+12*(1-int(s==t)-(d[s] if s==t else 0))
        D=d[s] if s==t else 0
        if k==l:
            return plus((2*B+u*(B//2+96*D),0),mul((-2*u,0),F[s][t]))
        return plus((B//2-24*D,0),mul((8+3*w*u*(d[s]-d[t]),0),F[s][t]))
    for w in (1,-1):
        A=[[get(i,j,w) for j in range(6)] for i in range(6)]
        need(sum(A[j][j][0] for j in range(6))==4608 and A==[[conj(u) for u in c] for c in zip(*A)],'trace and Hermiticity')
        m=[minor(A,i) for i in range(1,7)]
        print('sign',w,'leading determinants',m)
        if w==1:
            need(min(m)>0,'full rank')
            r=np.array([[x+np.sqrt(3)*1j*y for x,y in row] for row in A])/4608
            D=np.diag(d);F0=fourier(3)@np.diag([-3,1,2])@fourier(3).conj().T
            beta=(np.eye(3)+np.ones((3,3)))/6+(np.ones((3,3))-np.eye(3)-D)/96+np.array([[0,-1,1],[-1,0,0],[1,0,0]])/24
            r0=(np.kron(I2+(X+Z)/4,beta)+np.kron(Z,D/24-F0/96)
               +np.kron(X,-D/96+F0/24)+np.kron(Y,1j*(D@F0-F0@D)/64))/2
            need(np.max(abs(r0-r))<1.e-15,'matrix formula')
            print('floating diagnostic',crossed(r))
            for a,b in [(I2,np.eye(3)),(fourier(2),fourier(3))]:
                m=tables(r,bases=[(a,b)])[0]
                print('conditional biases',(m[0]-m[1])/m.sum(0))
        else:need(m[-1]<0,'negative partial transpose')
if __name__=='__main__':calc()
