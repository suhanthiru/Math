"""Mixed-integer feasibility of the O--A interval for a fixed 39-bit LHS.
Search only. A positive table is verified by monotonicity and covers."""
from mono import *
from scipy.sparse import coo_matrix
from scipy.optimize import milp,Bounds,LinearConstraint
import warnings,sys
warnings.filterwarnings('ignore', message='Unrecognized options')
def test(k,sel=7,seconds=120,full=1):
    X,d=unary(range(7))
    if sel==4:X=[x for x in X if not any(x[:3])]
    if not full:X=[x for x in X if sum(x)<=int(full or 7)]
    t=time.monotonic()
    m=len(X);w=len(BETA)
    idx={x:i for i,x in enumerate(X)}
    I=[];J=[];A=[];B=[];C=[]
    def put(columns,vals,b,c):
        I.extend([len(B)]*len(columns));J.extend(columns);A.extend(vals)
        B.append(b);C.append(c)
    for i,x in enumerate(X):
        put(range(i*w,(i+1)*w),[1]*w,k*sum(x),k*sum(x))
        for p in OTHER:
            b=k*sum(v for v,r in zip(x,LEFT) if p in r)
            put(range(i*w,(i+1)*w),[int(p in u) for u in RIGHT],b,np.inf)
        for j,a in enumerate(x):
            if a:
                q=idx[x[:j]+(a-1,)+x[j+1:]]
                for h in range(w):put([i*w+h,q*w+h],[1,-1],0,np.inf)
    Mat=coo_matrix((A,(I,J)),shape=(len(B),m*w)).tocsr()
    z=milp(np.zeros(w*m),integrality=1,bounds=Bounds(0,np.tile(np.array(BETA)*k,m)),constraints=LinearConstraint(Mat,B,C),options={'threads':1,'time_limit':seconds})
    print('scale',k,'axes',sel,z.message,z.mip_node_count,'s',round(time.monotonic()-t,3),flush=True)
    if z.x is not None:
        Z=z.x.round().astype(np.int32)
        assert (Z>=0).all() and (Z<=np.tile(np.array(BETA)*k,m)).all() and (Mat@Z>=B).all() and (Mat@Z<=C).all()
        np.save(f'tmp/interval_{sel}_{k}.npy',Z.reshape(m,w))
        return True
if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        if test(k,4,20):test(k,7,160)
