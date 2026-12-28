"""Full row rank over the tested interval using physical products."""
from det_barrier import *
@cache
def ops(t,h):
    M=perm(3);I=h*np.eye(81,dtype=np.int64)
    def F(i,j):return M[trans(i,j)]
    A=(I-t*F(0,2))@(I-t*F(1,3))
    B=(I-t*F(0,3))@(I-t*F(1,2))@M[P.index(K4[1])]
    def pt(X):return X.reshape((3,)*8).swapaxes(3,7).reshape(81,81)
    def pieces(X):return np.stack([X,F(0,1)@X,pt(pt(F(0,3))@pt(X))])
    return np.stack([pieces(A),pieces(B)])
@cache
def letter(L,t,h):
    Q=ops(t,h)
    out=[]
    for p in K4:
        if type(L[0])==int:
            j=sum(L[p[i]]*3**(3-i) for i in range(4))
            out.append(Q[:,:,j,j])
        else:
            x=kron([np.array(L[j],np.int64) for j in p])
            assert 81**2*int(abs(x).max())**2*int(abs(Q).max())<2**62
            out.append(x@Q@x)
    return np.array(out,object)
def evaluate(sites,t,h=100):
    L=[letter(g,t,h) for g in sites]
    s=[]
    for mode,n in ((1,0),(1,1),(1,2),(2,1),(2,2),(2,3)):
        row=0
        for J in combinations(range(3),n):
            z=prod(T[:,:,mode if i in J else 0] for i,T in enumerate(L))
            row+=sum(z[:,0]-z[:,1])
        s.append(row)
    return s
def find():
    words=[p for p in product(range(3),repeat=4) if p[0]==0 and p[1]<=1]
    sites=[]
    for t in combinations_with_replacement(words,3):
        if not all(any(j[i]!=j[i+1] for j in t) for i in (0,2)):continue
        A=Z([evaluate(s,1,2) for s in sites+[t]])
        if A.rank()>len(sites):sites.append(t)
        if len(sites)==6:break
    print(sites)
    return sites
def prove(sites):
    assert len(sites)==6
    for L in sites:
        assert all(any(j[i]!=j[i+1] for j in L) for i in (0,2))
    d=36
    y=Z([[Z([evaluate(s,49+i) for s in sites]).det()] for i in range(d+1)])
    # Evaluate at integer x, Bernstein basis x^j(1-x)^(36-j).
    M=Z([[i**j*(1-i)**(d-j) for j in range(d+1)] for i in range(d+1)])
    b=M.solve(y)
    assert all(z*b[0,0]>0 for z in b.entries())
    print('Bernstein signs',len(b.entries()),'strict, common sign',int(b[0,0]>0)*2-1)
def padding():
    a,b=(1,0,0),(0,1,0)
    for t in range(5):
        d=(1-t)**2
        for w,fac,hs in [((a,a,a,a),d,d),((a,a,b,b),1,0)]:
            Z=letter(w,t,1)
            assert (Z[:,:,:2]==fac).all() and (Z[:,:,2]==hs).all()
        def e(L):
            Z=letter(L,t,1)
            return Z[:,:,0]-Z[:,:,1]
        J=e((a,b,a,b))
        assert (J[:,0]==d).all() and (J[:,1]==t*t).all()
        Q=e((a,b,b,a))
        assert (Q[:,0]==1).all() and (Q[:,1]==0).all()
        F=e((a,b,b,b))*e(((1,-2,0),(1,-3,0),a,b))
        assert sum(F[:,0])==2*(1-t)*(1-6*t+3*t*t)
        assert sum(F[:,1])==-6*(1-t)*t*t
    print("padding and signed product polynomials verified")
if __name__=='__main__':
    assert __debug__
    prove(find())
    padding()
