"""Rational projection of the separated-scores Gram matrix. Regenerate
tmp/mid17.npz using shape_gram.py first. All accepted final data must
be checked independently by the two integer verifiers.
"""
from shape_gram import *
from itertools import product
from flint import fmpq_mat,fmpq
from pathlib import Path
from math import lcm,gcd
import json
def coord():
    (H,C,D,E,K,rot,C0),A,B,M,N,gens=system()
    scl=np.sqrt([1.]*3+[2.]*3+[6.]*3)
    T=num_mat(6*np.einsum('aij,bji->ab',H,fourier(3).conj().T@H@fourier(3)).real*scl/np.expand_dims(scl,1))
    U=coeffs_to_raw(A,C)
    V=np.diag((dij*mon(scl))[selectors])
    tt=la.block_diag(U,V)
    B0=np.linalg.inv(tt)
    mats=[num_mat(4*B0@la.block_diag(*G)@tt) for G in gens]
    gr=[]
    for r,s in product(range(3),range(2)):
        L=num_mat(4*np.linalg.matrix_power(mats[0]/4,r)@np.linalg.matrix_power(mats[1]/4,s))
        gr.append((L[:60,:60],L[60:,60:]))
    return T,tt,gr

def invariant(group,x,y):
    # Sparse Reynolds projection with row elimination only on the
    # small orbits of pairs of coordinate indices.
    m,n=group[0][x].shape[0],group[0][y].shape[0]
    rows={}
    for i in range(m):
        for j in range(i if x==y else 0,n):
            r=sum(np.outer(A[x][i],A[y][j]) for A in group)
            if x==y:r+=r.T.copy()
            v=r.ravel()
            while True:
                h=np.flatnonzero(v)
                if len(h)==0:break
                c=h[0]
                if c not in rows:
                    rows[c]=v//np.gcd.reduce(v[h])*np.sign(v[c])
                    break
                v=v*rows[c][c]-rows[c]*v[c]
    r=np.stack(list(rows.values()))
    print('basis',len(r),np.max(abs(r)),flush=True)
    return r.reshape(-1,m,n)

def herm(s):
    a=np.diag(s[:3]).astype(complex)
    for j in range(3):
        u,v=(j+1)%3,(j+2)%3
        a[u,v]=s[3+j]+np.sqrt(3)*1j*s[6+j]
        a[v,u]=a[u,v].conjugate()
    return a
def skew(s,d):
    return sum((s[3+i]**2+3*s[6+i]**2)*(d[(i+1)%3]-d[(i+2)%3])**2 for i in range(3))
def data(T,x,y):
    A=raw()
    rng=np.random.default_rng(5371)
    f=np.array([-17,3,17])
    F=(fourier(3)*f)@fourier(3).conj().T
    for _ in range({(0,0):195,(1,1):106,(0,1):162}[x,y]):
        s=rng.integers(-2,3,9)
        d=np.r_[rng.integers(-2,3,2),0]
        S=herm(s)
        B=S@S
        p=np.rint(B.diagonal().real).astype(int)
        n=sum(p)
        a=A@np.kron(d[:2],mon(s))
        if x==y==0:
            v=n*(p@(d*d))-(p@d)**2
            l=n*skew(s,d)
            yield a,a, fmpq(int(157*3*v+86*l),129)
        if x==y==1:
            b=mon(s)[selectors]
            yield b,b, fmpq(int(560*n*skew(s,f)),867)
        if x!=y:
            b=mon(T@s)[selectors]
            D=np.diag(d)
            z=-12*(np.trace(2*B@D@F+S@D@S@F).real*n-3*(p@d)*np.trace(B@F).real)
            if abs(z-round(z))>.002:raise ValueError('integer')
            yield a,b, fmpq(round(z))
def fit(T,group,x,y,J,prec):
    G=invariant(group,x,y)
    k=len(G)
    M=G.reshape(k,-1)
    c=la.solve(M@M.T,M@J.ravel(),assume_a='pos')
    print('invariance',la.norm(c@M-J.ravel()),flush=True)
    rows=[((a@G)@b).tolist()+[v] for a,b,v in data(T,x,y)]
    U=np.array([r[:-1] for r in rows],float)
    p=np.arange(k)
    R,rank=fmpq_mat([[v[i] for i in p]+[v[-1]] for v in rows]).rref()
    print('rank',rank,flush=True)
    expected={(0,0):177,(1,1):87,(0,1):143}
    if rank!=expected[x,y]:raise ArithmeticError('sample rank')
    W=np.array([[float(R[i,j]) for j in range(k+1)] for i in range(rank)])
    z=c[p]+la.lstsq(W[:,:-1],W[:,-1]-W[:,:-1]@c[p])[0]
    vals=[fmpq(round(prec*u),prec) for u in z]
    for i in range(rank):
        a=next(m for m in range(k) if R[i,m])
        vals[a]=R[i,k]-sum(R[i,j]*vals[j] for j in range(a+1,k))
    den=lcm(*(int(a.q) for a in vals))
    w=np.array([int(a*den) for a in vals],dtype=object)[np.argsort(p)]
    print('denominator',den,'correction',la.norm(np.array(w/den,float)-c),flush=True)
    Y=(w@M.astype(object)).reshape(J.shape)
    return Y,den
def project(prec=10**5,out='tmp/shape.json'):
    T,tt,group=coord()
    j=np.load('tmp/mid17.npz')['J']
    u=tt.copy()
    u[60:]*=17
    J=u.T@j@u
    v,a=fit(T,group,0,0,J[:60,:60],prec)
    w,b=fit(T,group,0,1,J[:60,60:],prec)
    f,c=fit(T,group,1,1,J[60:,60:],prec)
    h=lcm(a,b,c)
    g=w*(h//b)
    M=np.block([[v*(h//a),g],[g.T,f*(h//c)]])
    i=la.inv(u)
    eig=la.eigvalsh(i.T@np.array(M/h,float)@i)
    print(h,eig[:5],flush=True)
    if eig[0]<=0:raise ArithmeticError('increase precision')
    Path(out).write_text(json.dumps(dict(denominator=h,gram=M.tolist()),separators=(',',':'))+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',default='tmp/shape.json')
    p.add_argument('--precision',type=int,default=100000)
    a=p.parse_args()
    project(a.precision,a.out)
