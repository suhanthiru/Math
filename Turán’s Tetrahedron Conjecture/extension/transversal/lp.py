"""Finite consistency relaxation. Numerical discovery only."""
from hosts import *
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'.deps'))
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
def mv(ss,n):
    i=[];j=[];v=[]
    for k,s in enumerate(ss):
        for t,x in s.items():
            if x:
                i.append(k);j.append(t);v.append(float(x))
    return sparse.csr_matrix((v,(i,j)),shape=(len(ss),n))
def setup(tag):
    Tops=[(4,1),(3,2)]
    if '5' in tag:Tops=[(5,0)]+Tops
    A=Census(Tops)
    rules=list(A.conditions())
    M=mv([s for s,c,name in rules],A.n)
    rhs=np.array([c for s,c,name in rules],float)
    c=mv([A.objective()],A.n).toarray().ravel()
    log('Lp',M.shape,M.nnz)
    return A,M,rhs,c,rules
def report(A,x,c):
    for a,b in A.Tops:
        lo,hi=A.boundaries[a,b]
        mass=x[lo:hi]
        log('law',a,b,'weight',mass.sum(),'count',sum(mass>1.e-7),
            sorted(((round(float(y),8),g) for g,y in zip(A.records[a,b],mass) if y>1.e-9),reverse=True)[:12])
    def stat(a,b,op):
        return sum(float(v)*x[i] for i,v in A.average(a,b,op).items())
    log('h',stat(3,0,lambda g:int(bool(g&8))),'F',stat(2,1,lambda g:int(bool(g&8))))
    log('mixed',stat(3,0,lambda g:int((g&7) not in (0,7))),'purple',stat(2,2,lambda g:int(g&1 and g&32>0)))
def lp(tag):
    A,M,b,c,rules=setup(tag)
    res=linprog(-c,A_eq=M,b_eq=b,bounds=(0,None),method='highs')
    assert res.success,res.message
    log('solved',-res.fun)
    report(A,res.x,c)
    np.savez('lp'+tag+'.npz',x=res.x,eq=res.eqlin.marginals,cost=res.lower.marginals)
if __name__=='__main__':lp(sys.argv[1] if len(sys.argv)>1 else '4')
