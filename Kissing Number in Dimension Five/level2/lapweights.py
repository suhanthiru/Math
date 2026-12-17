"""Search signed polynomial graph bounds in the fixed-size relaxation."""
from laplacian import *
from profiles import main_list
from scipy.sparse import hstack, vstack, csr_matrix
from scipy.optimize import linprog

def setup(L,d,n=43,k=2):
    # Lower bin at x, upper at x+1, both endpoints. The next domain is
    # [-L[0]/256,1/2]. Require degree max sum of positive parts <=1.
    p=main_list(L)
    h=len(L)
    C=np.array([[r.count(i) for i in range(h)]+[n-1-len(r)] for r in p])
    t=[];j=[]
    for i,(a,b) in enumerate(zip(L+[-128],L[1:]+[256,L[0]])):
        r=np.linspace(-b/256,-a/256,k*(b-a)+1)
        t.extend(r);j.extend([i]*len(r))
    A=chebvander((4*np.array(t)+1)/3,d)
    Z=csr_matrix((-np.ones(len(t)),(range(len(t)),j)),shape=(len(t),h+1))
    M=vstack((hstack([A,Z]),hstack([csr_matrix((len(p),d+1)),C])),format='csr')
    rhs=np.r_[np.zeros(len(t)),np.ones(len(p))]
    bnds=[(None,None)]*(d+1)+[(0.,1.)]*(h+1)
    def best(v):
        ans=linprog(-np.r_[v,np.zeros(h+1)],A_ub=M,b_ub=rhs,bounds=bnds,method='highs-ds')
        if not ans.success:raise ValueError(ans.message)
        return ans.x[:d+1],ans.x[d+1:]
    return best
def search(W,m,d,LP,extra=1):
    V=chebvander((4*np.arange(-128,65)/128.+1.)/3,d)
    H=np.einsum('tc,tab->cab',V,W[:,:m,:m])
    F=la.inv(la.cholesky(H[0],lower=True))
    A=F@H@F.T
    cand=list(np.eye(m))+list(la.eigh(A[1])[1].T)
    if extra>1:cand+=list(np.random.default_rng(1313).normal(size=(extra,m)))
    top=-1
    for g in cand:
        prev=-1.e10
        for j in range(16):
            w,b=LP(np.einsum('i,cij,j->c',g,A,g))
            y,G=la.eigh(np.einsum('j,jik->ik',w,A))
            val=y[-1]
            g=G[:,-1]
            if val>top:top=val;opt=(w,b,g@F)
            if val<prev+1.e-10:break
            prev=val
    return top,opt
def run(filenames):
    L=[182,188,192,196,200,204,210,216,222,232,246]
    plans=[(m,9-2*m,setup(L,9-2*m)) for m in range(1,5)]
    for name in filenames:
        path=Path(__file__).parent/'certificates'/(name+'.npz')
        Z=np.load(path);X=Z['x4'];w=Z['w']/Z['w'].sum()
        n=int(Z['N']);assert n==43
        I=(128*X+128).astype(int)
        assert np.all(I==128*X+128)
        W=matrices(I,w,n,4,[])
        print(name,flush=True)
        for m,d,p in plans:
            u,(a,b,g)=search(W,m,d,p)
            print('p',m,'d',d,'ratio to 2/n',u*43/2,'raw max',u,'w',a.round(5),'p',g.round(4),flush=True)
if __name__=='__main__':run(sys.argv[1:])
