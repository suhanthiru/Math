"""Try a single Fisher separation certificate on a uniform Q law.
The R distribution has a Fourier coefficient with real part at least m
after rotating by theta. Here F (circulant) includes its scalar shift.
"""
from fair_sos import *
import time,argparse
def test(theta,m,d=None,solver='CLARABEL',target=157/43):
    tm=time.perf_counter()
    K0=off(np.exp(1j*theta))/2-m*I
    C=D+[I]
    E=P if d is None else [P[0]*np.cos(d)+P[1]*np.sin(d)]
    T=E+C
    n=len(T)
    R=cp.Variable((n,n),symmetric=True)
    M=[cp.Variable((n,n),symmetric=True) for v in P]
    H=[sym(mul(v)) for v in P]
    k=cp.Variable()
    constraints=[R>>0]
    parts=[]
    for i,A0 in enumerate(T):
        parts.append([None]*n)
        for j in range(i+1):
            B0=T[j]
            U=(cost(skew(A0),skew(B0))+sum(Z[i,j]*Y for Z,Y in zip(M,H))
                     -R[i,j]*sym(mul(K0)))
            V=sym(mul((A0@B0+B0@A0)/2))
            if j>=len(E):U+=k*V
            elif i>=len(E):U-=V
            if i!=j:
                L=cp.Variable((9,9))
                U+=L-L.T
                parts[j][i]=U.T
            parts[i][j]=U
    W=cp.bmat(parts)
    constraints.append(W >> 0)
    p=cp.Problem(cp.Minimize(k),constraints)
    try:p.solve(solver=solver)
    except Exception as exc:
        print('failure',theta,m,d,exc,flush=True);return
    dt=time.perf_counter()-tm
    if W.value is None:
        print('infeasible',round(theta,4),m,d,round(dt,3),flush=True);return
    print('rev',round(theta,4),m,d,round(float(k.value),7),p.status,round(dt,3),flush=True)
    return p
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--m',nargs='+',type=float,default=[.545,.575,.60])
    p.add_argument('--angles',nargs='+',type=float,default=[0.,.1,.2,.3,.4,.5,.6,.7,.8])
    p.add_argument('--solver',default='CLARABEL')
    args=p.parse_args()
    for m in args.m:
        for t in args.angles:test(t,m,solver=args.solver)
