"""Identify repair neighborhoods in a large approximate witness."""
from full8 import *
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
def failures(a,Z):
    P=a.P
    w=[]
    for i in range(0,len(a.E),80000):
        x,y,d=a.E[i:i+80000].T
        z=np.bitwise_count(P[Z[x]]^P[Z[y]])
        bad=(z[:,0]+z[:,1]>d)|(Z[x]<0)|(Z[y]<0)
        if bad.any():w.append(i+np.flatnonzero(bad))
    return np.concatenate(w)
first='full_T8_32_935_0_19_3_0_2_best'
def diagnose(name=first):
    a=Full(32);Z=np.load('tmp/'+name+'.npy')
    w=failures(a,Z);e=a.E[w];x,y,d=e.T
    v=np.unique(e[:,:2])
    print('bad',len(w),'at',len(v),'weights',np.bincount(d))
    print('C distribution',np.percentile(a.C[v],[0,10,25,50,75,90,100]))
    u=np.log2(a.keys[x]^a.keys[y]).astype(int)
    print('axes',np.bincount(u))
    print('mass',np.bincount(a.dx[v,-1]))
    H=a.hint()
    fixed=np.where(H>=0)[0]
    print('real mismatches',np.count_nonzero(H[fixed]!=Z[fixed]),'bad near real',np.count_nonzero(H[v]>=0))
    np.savez('tmp/involved.npz',w=w,V=v,E=e,T=a.keys[v],Z=Z[v],C=a.C[v],L=a.L)
    U=a.keys[v]
    for h in range(1,8):
        A=np.bitwise_count(U[:,None]^U[None,:])
        S=coo_matrix(A<=h);k,cl=connected_components(S,False)
        print('at distance',h,k,sorted(np.bincount(cl),reverse=True)[:10])
    for r in range(3):
        yes=np.zeros(len(Z),bool);yes[v]=True
        now=yes.copy()
        for i in range(0,len(a.E),400000):
            x,y,d=a.E[i:i+400000].T
            now[y[yes[x]]]=True;now[x[yes[y]]]=True
        v=np.flatnonzero(now)
        print('neighbors',r+1,len(v),'C single',np.count_nonzero(a.C[v]==1),'C<=32',np.count_nonzero(a.C[v]<=32),a.now())
if __name__=='__main__':diagnose(*sys.argv[1:])
