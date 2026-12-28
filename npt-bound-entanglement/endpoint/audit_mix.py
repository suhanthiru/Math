"""Independent floating-point construction by tensor contraction, with explicit margins.
Use verify_mix.py for the proof in integers.
"""
from qubit_anchor import *
import json
from pathlib import Path
def correction(n,h,r,p):
    if r<0:
        t=json.loads(Path(__file__).with_name('mix-%d%d%dL.json'%(n,h,-r)).read_text())
        J=np.array(t['values'])/t['den']
        assert la.eigvalsh(J)[0]>0
        u=2**(n+r)
        return J.reshape(u,len(p),u,len(p)).transpose(0,3,2,1).reshape(len(J),len(J))
    t=json.loads(Path(__file__).with_name('mix-%d%d%d.json'%(n,h,r)).read_text())
    u=2**(n-r)
    Q=np.kron(np.eye(len(p))-np.outer(p,p),np.eye(u))
    J=Q@np.array(t['values'])@Q/t['den']
    assert la.eigvalsh(J)[0]>-1.e-11
    return J.reshape(len(p),u,len(p),u).transpose(0,3,2,1).reshape(len(Q),len(Q))
def audit(n,h,margin,sets,skip=False):
    p=gen(n,'w%d'%h)
    a=words(3,n)
    Y={r:correction(n,h,r,p) for r in sets}
    worst=np.ones(2)*100.
    count=0
    for w,x,y,A,R in mats(p,n,'sorted' if skip else 'all'):
        if not any(w):
            # Check positivity of the full binary correction M0-R00 by spectral test.
            d=2**n
            O=np.lexsort((y,x))
            M=(A-R)[np.ix_(O,O)].reshape(d,d,d,d).transpose(0,3,2,1).reshape(d*d,d*d)
            eig=la.eigvalsh(M)
            assert eig[0]>-1.e-10
            assert sum(eig>1.e-9)==3**n-d
            continue
        count+=1
        ker=np.zeros_like(A)
        if 2 not in w:
            J=np.flatnonzero(np.all(a[x]!=2,axis=1))
            # Tensor order puts the distinguished sites last.
            order=np.argsort(w,kind='stable')
            i=a[x[J]][:,order]@2**np.arange(n)[::-1]
            r=w.count(1)
            j=a[y[J]][:,order[:n-r]]@2**np.arange(n-r)[::-1]
            u=2**(n-r)
            Z=np.zeros((len(A),u))
            Z[J,j]=p[i]
            assert la.norm(Z.T@Z-np.eye(u))<1.e-11
            ker=Z@Z.T
            assert la.norm((A-R)@Z)<1.e-11
            if r in sets:
                E=np.ix_(i*u+j,i*u+j)
                R[np.ix_(J,J)]+=Y[r][E]
            if -r in sets:
                J=np.flatnonzero(np.all(a[y]!=2,axis=1))
                i=a[x[J]][:,order[:n-r]]@2**np.arange(n-r)[::-1]
                j=a[y[J]][:,order]@2**np.arange(n)[::-1]
                E=np.ix_(i*len(p)+j,i*len(p)+j)
                R[np.ix_(J,J)]+=Y[-r][E]
        H=A-R
        assert la.norm(H@ker)<1.e-10
        f=la.eigvalsh(H+ker,subset_by_index=[0,0])[0]
        g=la.eigvalsh(A+R,subset_by_index=[0,0])[0]
        worst=np.minimum(worst,[f,g])
        if min(f,g)<1./margin-1.e-10:raise AssertionError((w,f,g))
    print(n,h,count,'sectors. Minima, kernel moved to 1',worst,'required',1./margin,flush=True)
if __name__=='__main__':
    audit(3,1,100,[])
    audit(4,1,5000,[1])
    audit(4,2,2000,[1])
    audit(5,1,10000,[1,2],skip=True)
    audit(5,2,100000,[1,-1,2],skip=True)
