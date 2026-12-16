"""Geometric-mean compression of the full coherence penalty.
Use the Hermitian Schur kernels in the Q basis. The lower bounds
'geo', 'inverse' and 'logfirst' are independent trial functions.
"""
from score_tests import measured
from coherence_relax import *
def sqmat(a,U):
    return (U*np.sqrt(a))@adj(U)
def rootder(a,U,K):
    b=np.sqrt(a)
    return U@((adj(U)@K@U)/(b[:,None]+b))@adj(U)
def Td(x):
    a=T(x*x)
    return np.divide(1/(1-x*x)-a,x,out=2*x/3,where=abs(x)>3.e-6)
def test(B,H,x,z):
    P=(B+H)/2;Q=(B-H)/2
    a,U=eig(P);b,V=eig(Q)
    S=sqmat(a,U);W=sqmat(b,V)
    p=B.diagonal().real
    g=np.sqrt(1-x*x)
    u=T(x*x)
    D=p/u
    y=u*z
    w=p*z
    M=np.diag(g*p)-2*S*W.conj()
    F=(U[:,:,None]*V.conj()[:,None,:]).reshape(len(a),-1)
    K=2*(F*mean(a,b).ravel())@adj(F)
    A=np.diag(D)-2*M/np.pi
    out={}
    out['geo']=(2/np.pi)*np.vdot(y,M@y).real
    out['inverse']=np.vdot(w,np.linalg.solve(A,w)-y).real
    out['logfirst']=np.vdot(y,(np.diag(D)-K)@y).real
    out['ratio-diff']=np.linalg.eigvalsh(A-K)[0]
    return out
def summary(rows):
    stats=[]
    for r in rows:
        B,H,F,x,z=measured(r)
        result=test(B,H,x,z)
        if result.pop('ratio-diff')<-1.e-10:raise ArithmeticError('bound')
        sc=-r['cost']
        for k in list(result):
            result[k]=(result[k]+r['loss'])/sc
        stats.append(result)
    print(len(stats),'rows')
    for k in stats[0]:
        p=[x[k] for x in stats]
        print(k,'minimum/median',*np.round([min(p),np.median(p)],5),'failures',sum(z<1 for z in p))
if __name__=='__main__':
    for name in ['coherence-ratios','odd']:
        rows=[r for r in map(json.loads,open('results/'+name+'.jsonl')) if r.get('n',3)==3 and r.get('ratio')]
        print(name)
        summary(rows)
