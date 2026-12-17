"""Look for actual admissible four-site rows where removing the edge term
from a frozen certificate would make the unchanged kernel fail.
The search is numerical. impactexact.py checks proposed coordinates.
"""
from separate import *
import audit,tomar,zipfile
from flint import fmpz_mat
from fractions import Fraction as Q

def coefficients(path):
    K=Kernel(14,20)
    F=np.zeros(K.n)
    U0=np.zeros((11,11),dtype=np.int64)
    U0[0,0]=1<<32
    for j in range(1,11):
        V=U0[j]
        for i,w in enumerate(U0[j-1,:j]):
            V[i]-=w//4;V[abs(i-1)]+=w*3//8;V[i+1]+=w*3//8
    with zipfile.ZipFile(tomar.DEFAULT) as z:
        bits,tags=tomar.info(z)
        m=audit.Move(path,tags)
        for b in K.blocks:
            u,v=b.lam
            A,g=m.setup(z,str(u)+'_'+str(v),False)
            T=[];lamb=[]
            for s,r,k in b.basis:
                T.append([int(U0[r,q]) if s==a and k==f else 0 for a,q,f in b.basis])
                lamb.append((1<<(u+v))/K.scale[u,v,k])
            U=fmpz_mat(T)
            G=U.transpose()*fmpz_mat(A)*U
            M=np.asarray(G.tolist(),dtype='d')*(2.**(-bits-64)/g)
            D=np.array(lamb)
            F[b.sl]=b.vec(M*D[:,None]*D)
        eta=(m.change+(1<<216))/float(1<<bits)
    print('loaded',F[0],F.min(),F.max(),'eta',eta,flush=True)
    return Dual(K,F,0),eta

def search(path,support,top=120,steps=40):
    dual,eta=coefficients(path)
    X=np.load(support)['x4']
    X=np.vstack((X,random(4,1700,423457)))
    k=4;best=-1e100
    T=local(k,X,simple(eta))
    y=scores(dual,k,X,2)
    print('sample maximum without edge',y.max(),'with',max(y+T),'positive',np.sum(y>0),flush=True)
    interest=-T/np.maximum(1.e-13,-y)
    I=np.unique(np.r_[diverse(X,y,top,3),diverse(X,interest,top,3),diverse(X,y+T,top//2,3)])
    opt=[X[I]]
    y0=y[I];t0=T[I]
    print('direct difference',abs(y0-dual.eval(4,X[I])[0]).max(),'max recovery fraction',max(interest),flush=True)
    for frac in [0.,.5,.9]:
        dual.h=simple(eta*frac)
        pts,score=improve(dual,k,X[I].copy(),steps,2)
        opt.append(pts)
        dual.h=simple(0.)
        w=dual.eval(k,pts)[0];r=local(k,pts,simple(eta))
        print('after',frac,'maximum',max(w),'with term',max(w+r),
              'positive',sum(w>0),'ratio',max(-r/np.maximum(1.e-13,-w)),flush=True)
        if np.any(w>1.e-9):break
    P=np.vstack(opt)
    Y=dual.eval(k,P)[0]
    T=local(k,P,simple(eta))
    print('best raw',P[np.argmax(Y)].tolist(),Y.max(),T[np.argmax(Y)])
    V=Y/np.maximum(1.e-13,-T)
    print('smallest factor',P[np.argmax(V)].tolist(),V.max())
    np.savez(BASE/'scratch'/(Path(path).name.split('.')[0]+'-impact.npz'),X=P,R=Y,B=T)
if __name__=='__main__':
    search(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))
