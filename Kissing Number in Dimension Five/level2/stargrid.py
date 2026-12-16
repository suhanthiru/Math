"""Enlarge a grid support to include every allowed triple of cap-height bins."""
from profiles import *
from support import load,save,coalesce,BASE
from grid import valid

def build(source,name,levels,D=128):
    if any((x*D)%256 for x in levels):raise ValueError('threshold not on grid')
    xs,w=load(BASE/'scratch'/(source+'.npz'))
    rng=np.random.default_rng(52348)
    patterns=main_list(levels)
    # Choose three negative heights, setting the other three products to
    # 1/2. The Schur complement at the root is positive semidefinite exactly
    # when the cap-ellipsoid test is satisfied for the three heights.
    pts=[]
    for P in patterns:
        if len(P)!=3:continue
        a=[-levels[k]*D//256 for k in P]
        pts.append(a+[D//2]*3)
    X=np.array(pts,dtype=np.int64)
    if not valid(X,D).all():raise ArithmeticError('bad apex')
    data=[X]
    # More configurations near the admissible boundary. Vary the three
    # mutual cosines and the actual heights within a bin.
    for j in range(15):
        t=X.copy()
        if j>=4:
            s=np.searchsorted(levels,-256*X[:,:3]/D,side='right')
            Z=np.array([*levels,258])[s]*D//256
            t[:,:3]=-rng.integers(-X[:,:3],Z)
        t=t[valid(t,D)]
        if j==0:dr=np.ones((len(t),3),int)
        elif j<=3:dr=np.broadcast_to(np.eye(3,dtype=int)[j-1],(len(t),3))
        else:dr=rng.random((len(t),3))
        lo=np.zeros(len(t));hi=np.full(len(t),float(D))
        z=t.copy()
        for _ in range(11):
            mid=(lo+hi)/2
            z[:,3:]=t[:,3:]-np.rint(dr*mid[:,None]).astype(int)
            ok=valid(z,D)
            lo[ok]=mid[ok];hi[~ok]=mid[~ok]
        z[:,3:]=t[:,3:]-np.rint(dr*lo[:,None]).astype(int)
        data.append(z)
    allpts=np.unique(np.vstack(data),axis=0)
    if not valid(allpts,D).all():raise ValueError('infeasible')
    xs[-1]=np.vstack([xs[-1],allpts/D])
    w=np.r_[w,np.full(len(allpts),.008)]
    xs,w=coalesce(xs,w)
    save(BASE/'scratch'/(name+'.npz'),xs,w)
    X=xs[-1];v=w[-len(X):]
    print('added',len(allpts),'output',list(map(len,xs)),flush=True)
    s,g,H,B,mu,nu=analysis(X,v,levels)
    check=main_list(levels)
    if len(s)+len(g)!=len(check):raise ArithmeticError('missing height bins')
    # Check the elimination on uniform artificial profile probabilities.
    prob=np.ones(len(s)+len(g))/len(check)
    target=np.array([sum(y*embed(q,k) for y,q in zip(prob,s+g)) for k in s])
    U,R=invert(s,g)
    err=np.max(abs(target@U+prob[len(s):]@R-prob[:len(s)]))
    if err>=1.e-11:raise ArithmeticError(err)
    print('PASS artificial profile inversion',err)
if __name__=='__main__':
    build(sys.argv[1],sys.argv[2],list(map(int,sys.argv[3].split(','))))
