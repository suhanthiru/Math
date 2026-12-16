"""Fixed ternary score shape in a two by three relaxation.
Discovery SDP. B_ab encodes beta times the monomials t_a*t_b with
t=(1, shift, scale). K_a encodes K times t_a. P is the singleton.
No result of the floating optimization is used as a certificate.
"""
import numpy as np
import cvxpy as cp
import time,json,argparse
from binary_odd import u,wt,k
I=np.eye(3)
P=np.ones((3,3))/3
Pi=I-P
s2=1./np.sqrt(2.)
sym=np.array([np.outer(e,e) for e in I]+[s2*(np.outer(I[i],I[j])+np.outer(I[j],I[i])) for i,j in [(1,2),(2,0),(0,1)]]).reshape(6,9)
sk=np.array([s2*(np.outer(I[i],I[j])-np.outer(I[j],I[i])) for i,j in [(1,2),(2,0),(0,1)]]).reshape(3,9)
def prog(p,t,x,z,level=1,wy=True,split=False,physical=False,verbose=False):
    g=np.array([-1.,t,1.])
    x=np.array(x)
    z=np.array(z)
    B={}
    cons=[]
    for a in range(3):
        for b in range(a,3):
            r=cp.Variable((3,3),symmetric=True)
            B[a,b]=B[b,a]=r
            cons.append(cp.trace(r@P)==p*cp.trace(r))
    cons.append(cp.trace(B[0,0])==1)
    cons.append(cp.bmat([[B[a,b] for b in range(3)] for a in range(3)])>>0)
    K=[cp.Variable((3,3),symmetric=True) for a in range(3)]
    for a in range(3):
        cons.extend([cp.trace(K[a])==p*cp.trace(B[0,a]),cp.trace(Pi@K[a])==0,
                     cp.diag(K[a])==cp.diag(B[a,1])+cp.multiply(g,cp.diag(B[a,2]))])
    if physical:
        V=[x[1]*B[0,a]+(x[0]-x[1])*K[a] for a in range(3)]
        cons.extend([B[0,0]-V[0]>>0,B[0,0]+V[0]>>0])
        for i in range(3):
            cons.extend([B[0,0]+h*(x[1]*B[0,0]+(x[0]-x[1])*(B[0,1]+g[i]*B[0,2]))>>0 for h in [1.,-1.]])
            cons.append(B[0,0]-(x[1]**2*B[0,0]+2*x[1]*(x[0]-x[1])*(B[0,1]+g[i]*B[0,2])+
                         (x[0]-x[1])**2*(B[1,1]+2*g[i]*B[1,2]+g[i]**2*B[2,2]))>>0)
    def gram(h,R):
        def f(B):
            return R@(cp.kron(B,I)*((1.+h)*.5)+cp.kron(I,B)*((1.-h)*.5))@R.T
        return cp.bmat([[f(B[a,b]) for b in range(3)] for a in range(3)])
    def val(G,vec,R):
        y=cp.vstack([R@cp.reshape(q,(9,1),order='C') for q in vec])
        e=cp.Variable((1,1))
        cons.append(cp.bmat([[G,y],[y.T,e]])>>0)
        return e[0,0]
    loss=cp.Variable()
    v=cp.trace(K[1])+cp.sum(cp.multiply(g,cp.diag(K[2])))
    cons.append(loss>=val(gram(1/np.sqrt(3.),np.eye(9)),K,np.eye(9))-v)
    cons.append(loss>=0.)
    if wy:
        for a in [1/6,1/3,.5,2/3,.75,.875]:
            cons.append(loss>=a*p*(1.-p)-a/(3.-2.*a)*(v-p*p))
    roots=z/(1.-np.outer(u*u,x*x))
    G=roots.T@(wt[:,None]*roots)
    a,U=np.linalg.eigh(G)
    Gw=np.sqrt(np.maximum(a,0.))[:,None]*U.T
    D=[]
    for w in Gw:
        m=[]
        for i in range(3):
            beta=B[0,i];H=x[1]*beta+(x[0]-x[1])*K[i]
            V=((beta+H)@((1.-x[0])*w[0]*P+(1.-x[1])*w[1]*Pi)
               -((1.+x[0])*w[0]*P+(1.+x[1])*w[1]*Pi)@(beta-H))/(2*(x[0]-x[1]))
            m.append(V)
        D.append(m)
    def cost(R):
        G=gram(0.,R)
        return sum(val(G,d,R) for d in D)
    H=cost(sym);S=cost(sk)
    target=cp.maximum(H,S if split else .5*(H+S))
    problem=cp.Problem(cp.Minimize(loss+target),cons)
    opts=dict(max_iter=300,tol_gap_abs=2.e-9,tol_feas=2.e-9,verbose=verbose)
    result=problem.solve(solver='CLARABEL',**opts)
    T=np.array([p,1.-p])
    e=(k(x@T,z@T)-k(x,z)@T)/(x[0]-x[1])**2
    return dict(p=float(p),t=t,x=x.tolist(),z=z.tolist(),value=result,e=e,ratio=result/e if e>0 else None,
                 L=loss.value.item(),H=H.value,S=S.value,V=v.value,
                 beta=B[0,0].value.tolist(),shift=cp.trace(B[0,1]).value,scale=cp.trace(B[0,2]).value,
                 m2=cp.trace(B[1,1]+B[2,2]).value,status=problem.status)
def run(j):
    p,x,z,t,wy,split,physical=j
    try:return prog(p,t,x,z,wy=wy,split=split,physical=physical)
    except Exception as e:return dict(status=str(e),p=p,t=t)
if __name__=='__main__':
    from single_moments import examples
    from concurrent.futures import ProcessPoolExecutor
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=3)
    p.add_argument('--split',action='store_true')
    p.add_argument('--no-wy',action='store_true')
    p.add_argument('--physical',action='store_true')
    p.add_argument('--shapes',nargs='+',type=float,default=[1.,.90,.5])
    p.add_argument('--out',default='results/fixed-shape.jsonl')
    a=p.parse_args()
    rows=examples()+[(.01521,[.85864,.69964],[.13478,.24898]),(.18,[.05,.998],[.998,.001])]
    start=time.monotonic()
    with ProcessPoolExecutor(a.workers) as pool,open(a.out,'w') as f:
        for r in pool.map(run,[(p,x,z,t,not a.no_wy,a.split,a.physical) for p,x,z in rows for t in a.shapes]):
            print(json.dumps(r,default=lambda v:v.tolist()),file=f,flush=True)
            print(r['p'],r['t'],r['status'],r.get('ratio'),r.get('m2'),round(time.monotonic()-start,1),flush=True)
