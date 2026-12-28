"""Exact one-site matrices for the matrix absolute-sum inequality."""
from flint import fmpz_mat

def cert(d):
    h=d*d
    def mat(n,m,f):return fmpz_mat([[int(f(i,j)) for j in range(m)] for i in range(n)])
    I=mat(h,h,lambda i,j:i==j)
    F=mat(h,h,lambda i,j:i==j%d*d+j//d)
    Phi=mat(h,h,lambda i,j:i//d==i%d and j//d==j%d)
    P=2*I-F
    V=mat(h,d,lambda i,j:i==j)
    W=[V,(I-Phi)*V]
    U=mat(d,d,lambda i,j:(i==j)*(1+(j==0)))
    assert V.transpose()*(2*I-Phi)*V*U==2*mat(d,d,lambda i,j:i==j)
    def pt(A):
        return mat(h,h,lambda i,j:A[j//d*d+i%d,i//d*d+j%d])
    K=[[pt(Y*U*Z.transpose()) for Z in W] for Y in W]
    G=mat(h,h,lambda i,j:i==j and i//d==0 and i%d!=0)
    G=G+mat(h,h,lambda i,j:(i//d!=0 and i%d!=0 and j//d!=0 and j%d!=0)*P[i,j])
    D=[P-G,G]  # D1=E00 on mixed sectors.
    dims=[]
    for s in (1,-1):
        Q=mat(2*h,2*h,lambda i,j:2*int(i//h==j//h)*D[i//h][i%h,j%h]+s*K[i//h][j//h][i%h,j%h])
        assert Q==Q.transpose()
        p=list((-Q).charpoly())
        assert min(p)>=0
        dims.append(2*h-next(i for i,t in enumerate(p) if t))
    print('dimension',d,'pencil size',2*h,'plus and minus ranks',*dims)
if __name__=='__main__':
    assert __debug__
    for d in range(2,8):cert(d)
