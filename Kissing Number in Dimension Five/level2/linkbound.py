"""Candidate inequalities for near-contact edges inside each vertex link.

Let D be a point's number of near neighbours. Projecting them to S^3
gives a code of maximum cosine s. Bound the proportion with cosine >= b.
This is a sampled numerical optimization, never a proof by itself.
"""
from localbv import *
import sys,math,json
def marked(U,b):
    return np.mean(U>=b,axis=1)
def layer(s,b,n):
    q=grid(s,n)
    P=[q]
    # repeat the boundary facets at both endpoints near contact.
    for r in [s,b,.5*(b+s)]:
        X=grid(r,n)
        X[X[:,0]>r-1e-9,0]=r
        for k in [1,2,3]:
            Y=X[:,:].copy()
            Y=Y[Y[:,k-1]>r-1.e-8]
            Y[:,:k]=r
            P.append(Y)
    out=unique(np.vstack(P))
    out[np.abs(out-s)<1.e-10]=s
    out[np.abs(out-b)<1.e-10]=b
    return out
def find_bound(N,d,s=1669/5000,b=499/1500,mesh=14,loops=3,verbose=False,path=None):
    # If two near contacts of x are themselves near, the dot product
    # on the projected unit sphere is at least (a-1/4)/(3/4)=499/1500.
    t0=time.monotonic()
    K=Three(d,2*d,s,N,4)
    U=layer(s,b,mesh)
    V=layer(s,b,mesh+8)
    print('degree',d,'N',N,'near threshold',b,'cutoff',s,'initial',len(U),flush=True)
    for rep in range(loops):
        T=K.rows(U)
        for m,L,Q in K.metric:T[:,m.sl]=T[:,m.sl]@Q.T
        A=Rows(np.column_stack([T,-np.ones(len(U))]))
        del T
        c=marked(U,b)
        e=np.zeros(K.n+1);e[-1]=1.
        x=np.full(len(U),.98/len(U))
        keep=[]
        def cb(i,z,v):
            keep[:]=[z]
            return False
        with contextlib.redirect_stdout(sys.stdout if verbose else io.StringIO()):
            try:z=solve(A,K.cone,e,c,x,mu0=1.e-5,pshift=.01,reg=4.e-14,refine=1,steps=53,frac=.945,tol=1.e-8,callback=cb)
            except (np.linalg.LinAlgError,ArithmeticError):z=keep[0]
        top=z.y[-1];theta=z.y[:-1].copy()
        for m,L,Q in K.metric:theta[m.sl]=m.vec(L.T@m.mat(z.y)@L)
        v=K.score(V,theta)+marked(V,b)
        w=K.score(U,theta)+c
        print('round',rep,'dual',round(top,8),'mean degree',round((N-1)*top,6),'link edges',round(math.comb(N,2)*top,5),
              'tested',round(max(w),7),'dense edges',round(max(v)*math.comb(N,2),5),'elapsed',round(time.monotonic()-t0,1),flush=True)
        if path:np.savez(BASE/'scratch'/(path+'.npz'),X=U,p=z.x,theta=theta,d=d,top=2*d,S=s,N=N,m=4,b=b,objective=top)
        ids=np.argsort(-v)[:350]
        add=V[ids[v[ids]>top+1.e-5]]
        if len(add)==0:break
        U=unique(np.vstack([U,add]))
    return theta,top
if __name__=='__main__':
    d=int(sys.argv[1])
    for x in sys.argv[2:]:
        n=int(x)
        find_bound(n,d,path='link%d_%d'%(n,d))
