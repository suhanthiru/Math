"""Compute a sufficient test using QZ, QX, RZ and RX only, all in nats.
All entries use Alice-first array order. This binary64 evaluator is diagnostic.
"""
import numpy as np
from scipy.special import entr
from cqc import (X,Z,I2,ket,proj,tables,fourier,unit,info,MI,random_vec,
                 gram,reduce)

C=np.sqrt(8./3)
def h(x):
    return entr(np.clip((1.+x)/2,0.,1.))+entr(np.clip((1.-x)/2,0.,1.))
def post(P):
    b=P.sum(axis=0)
    return b,np.divide(P[0]-P[1],b,out=np.zeros_like(b),where=b>0)

def knots(u,v):
    """Yield consecutive affine coefficients A*t+B for the maximum of three hinges."""
    def affine(uv,t):
        p,x=uv
        m=p@x
        z=(x>t)
        return np.array([-(p@z)+float(m>t),p@(z*x)-m*(m>t)])
    pts=np.unique(np.clip(np.r_[-1.,1.,u[1],v[1],u[0]@u[1],v[0]@v[1]],-1.,1.))
    for a,b in zip(pts[:-1],pts[1:]):
        t=(a+b)*.5
        x,y=affine(u,t),affine(v,t)
        L=np.array([x,y,(x+y)/C])
        cuts=[a,b]
        for i,j in ((0,1),(0,2),(1,2)):
            r,s=L[i]-L[j]
            if r and a<-s/r<b:cuts.append(-s/r)
        cuts=sorted(set(cuts))
        for l,r in zip(cuts[:-1],cuts[1:]):
            A,B=L[np.argmax(L@np.array([(l+r)/2.,1.]))]
            yield l,r,A,B

def lower(u,v):
    # (A*t+B)/(1-t^2) = (B+A)/(2(1-t)) + (B-A)/(2(1+t)).
    val=0.
    for a,b,A,B in knots(u,v):
        if b<1:val+=.5*(B+A)*np.log1p((b-a)/(1.-b))
        if a>-1:val+=.5*(B-A)*np.log1p((b-a)/(1.+a))
    return val

def test_four(P):
    """P[M][N] for M in Q,R and N in Z,X."""
    posterior=[[post(v) for v in q] for q in P]
    J=np.array([[MI(v) for v in q] for q in P])
    B=[lower(posterior[0][n],posterior[1][n]) for n in range(2)]
    E=[]
    for i,((p,z),(q,x)) in enumerate(posterior):
        if not np.allclose(p,q,atol=1.e-12,rtol=0.):raise ValueError('Bob marginal')
        E.append(h(np.hypot(p@z,p@x))-p@h(np.hypot(z,x))-J[i].sum())
    return dict(terms=J.tolist(),B=B,E=E,
                bound=max(E[0]+B[1]-J[1,1],E[1]+B[0]-J[0,0]))
def four(y):
    return [tables(y,bases=[(A,M) for A in (I2,fourier(2))])
           for M in (np.eye(3),fourier(3))]
def example():
    c=np.cos(np.pi/8);s=np.sin(np.pi/8)
    w=np.sqrt(3)/2*np.kron([c,s],ket(3))+.5j*np.kron([-s,c],unit([0.,1.,1.]))
    return .9*proj(w)+np.eye(6)/60
def transpose_a(y):
    return y.reshape(2,3,2,3).transpose(2,1,0,3).reshape(6,6)
def stress(rng,number=1000):
    from controls import crossed
    best=np.inf;best_cross=np.inf;covered=0
    for i in range(number):
        y=gram(random_vec(rng,(6,1+i%6)))
        f=test_four(four(y))
        g=crossed(y)
        best_cross=min(best_cross,max(g['crossed1'],g['crossed2'])-f['bound'])
        best=min(best,g['gap']-f['bound'])
        covered+=int(f['bound']>=0)
    return dict(count=number,min_slack=best,min_crossed_slack=best_cross,covered=covered)

if __name__=='__main__':
    from controls import onplane
    print('ratio threshold',(C-1)/(1-5*C/23),'collinear margin',2/C-28/23)
    for desc,s in [('entangled',example()),('failed crossed',onplane())]:
        print(desc,info(s),test_four(four(s)),
              'min_eig_PT',np.linalg.eigvalsh(transpose_a(s))[0])
    print(stress(np.random.default_rng(14909)))
