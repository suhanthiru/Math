"""Weaker family via polynomial interpolation in t>=2.
Normalise by (t+1), with leading slope b.
"""
from front import *
def run(slope=.72,intercept=-.3,start=2.,name='tmp/weak.npz',lead=True):
    X,Y,W,T,bs,U,g=prepare()
    M=la.block_diag(U,U)
    h,i,p=[M@v for v in directions(g)]
    n=len(T)
    J=(1+start)*X+3*start*(slope*start+intercept)*Y-1.5*start*W
    H=X+3*(2*slope*start+intercept)*Y-1.5*W
    D=np.zeros((3,n*2+1,120,120))
    D[0,0]=J;D[1,0]=H;D[2,0]=3*slope*Y
    D[0,1:n+1]=T;D[1,n+1:]=T
    K=la.null_space(Y,rcond=1e-7)
    E=[D[1]@v[:,0]@K for v in [i,p]]
    O=affine_slack(np.hstack(E).T)
    J,H,L=[project(d,O)for d in D]
    seen=set();cons=[]
    y=cp.Variable(len(J)-1);r=cp.Variable()
    for B in bs:
        b=B.shape[1]
        sig=(b,tuple(round(la.norm(B.T@J[j]@B),5) for j in range(min(4,len(J)))))
        if sig in seen:continue
        seen.add(sig)
        A,C,E=[B.T@m@B for m in (J,H,L)]
        w,P=la.eigh(E[0])
        F=P[:,w<1.e-7]
        if F.size:
            R=F.T@B.T@np.column_stack((i,p))
            Z=np.eye(len(R)) if la.norm(R)<1e-7 else la.null_space(R.T,rcond=1e-6)
            if Z.size:cons.append(compact(Z.T@F.T@C@F@Z,y)>>.1*r*np.eye(Z.shape[1]))
        for v in (0.,.75,2.5,8.,40.,5000.):
            Y0=P/np.sqrt(1+v*v*np.maximum(0,w))
            AA=Y0.T@(A+v*C+v*v*E)@Y0
            cons.append(compact(AA,y)>>r*np.eye(b))
    print('distinct',len(seen),len(cons),flush=True)
    prob=cp.Problem(cp.Maximize(r-1.e-6*cp.sum_squares(y)),cons)
    prob.solve(solver='CLARABEL')
    print('opt',prob.status,r.value,flush=True)
    J,H,L=numeric(np.stack([J,H,L]),y.value)
    for v in (0,.2,1,3,10,100,5000):
        w=la.eigvalsh(J+v*H+v*v*L)
        print(v,np.round(w[[0,2,8,11,12]],7),flush=True)
    big=la.block_diag(U,U)
    P=big.T@np.stack([J,H,L])@big
    np.savez(name,S=P,start=start,slope=slope,intercept=intercept)
if __name__=='__main__':
    run()
