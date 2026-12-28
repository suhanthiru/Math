"""Numerical cross-check in unit-normalized ordinary path coordinates.
This independent audit uses the floating path library, not exact_paths
or the rational checking routines. The sign proof is in verify_boson4.py.
"""
from boson_tests import *
import gzip,json,hashlib
from pathlib import Path

@cache
def weight(l,t,v):
    # Read the normalized symmetric vector at its first elementary path.
    w=min(sym(l,t,v),key=lambda pair:pair[0])
    p,coeff=w
    g=1.
    sign=1 if t>0 else -1
    for a,b in zip((l,)+p,p):
        h=next(i for i in range(len(a)) if a[i]!=b[i])
        for i in range(len(a)):
            if (h-i)*sign<=0:continue
            k=(a[i]-i-a[h]+h)*sign
            g*=k/(k-1)
    return g/coeff**2
def metrics(d,T):
    return {l:np.array([prod(weight(u,t,v) for u,t,v in zip(((0,)*d,)+p,T,p)) for p in V])
            for l,V in grouped(d,T).items()}

def gauge(data):
    H=[]
    for d,t,r in ((3,4,3),(2,1,4)):
        H.append(np.concatenate([np.sqrt(dim(l)*np.outer(s,s)).ravel()
                 for l,s in metrics(d,(t,)*r).items()]))
    row=np.array(data['gauge'],float)*np.outer(*H)*np.sqrt(15)/float(data['den'])
    return iso_rows(4,c31()[0]).T@row.ravel()

def multipliers(col,raw,den):
    s=tuple(sorted(iz(col),reverse=True))
    u=metrics(3,tuple(4*t for t in s));v=metrics(2,s)
    RH,a=offsets(3,tuple(4*t for t in s));RQ,b=offsets(2,s)
    Z=np.zeros((a,b));least=1.e40
    for l,q,M,H in raw:
        l,q=tuple(l),tuple(q)
        E=np.sqrt(np.kron(u[l],v[q]))[:,None]*np.array(M,float)
        orth,T=la.qr(E,mode='economic')
        Y=T@(np.array(H,float)/float(den))@T.T
        least=min(least,la.eigvalsh(.5*(Y+Y.T))[0])
        X=(orth@Y@orth.T)*sqrt(dim(l)*dim(q))
        a,h=RH[l];b,k=RQ[q]
        Z[a:a+h*h,b:b+k*k]=X.reshape(h,k,h,k).transpose(0,2,1,3).reshape(h*h,k*k)
    pt=[i for i,t in enumerate(col) if t<0]
    R,_=act(3,4,4,pt);B,_=act(2,1,4,pt)
    H=R.T@Z@B
    print('slots',pt,'multiplier min normalized',least,'isometry error',abs(la.norm(Z)-la.norm(H)),flush=True)
    assert least>1.e-8
    return H.ravel()
def run():
    p=Path(__file__).with_name('boson4.json.gz')
    data=json.loads(gzip.decompress(p.read_bytes()))
    print('sha256',hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
    t=perf_counter()
    col=c31()[0]
    A,tags=basis_op(4,col)
    total=sum(multipliers(c,Z,data['den']) for c,Z in zip(c31()[1:],data['positive']))
    x=objective(4,col)
    D=gauge(data)
    y=x-A.T@total-D
    shifted=0;rank=0;lo=1.;lo3=1.
    for (l,m),T in split(y,tags):
        if l[-1]:
            T-=np.eye(len(T))*sqrt(dim(l)*dim(m))/20000
            shifted+=1
            if la.norm(T)>0:lo3=min(lo3,la.eigvalsh(T)[0]/sqrt(dim(l)*dim(m)))
        h=la.eigvalsh(T)
        rank+=sum(h>1.e-9)
        lo=min(lo,h[0])
    print('shifted',shifted,'least',lo,'least shifted normalized',lo3,'rank sum',rank,flush=True)
    assert lo>-3.e-12 and lo3>1.e-7 and rank==355
    rng=np.random.default_rng(5734411231)
    errors=[]
    for j in range(12):
        a,b=randompoint(4,rng,j>=8)
        z=moment(a,b,col)
        errors.append(abs(direct(a,b)-x@z))
        errors.append(abs(z@D))
        assert min(z@y,z@(A.T@total))>-2.e-12
        if j>=8:assert abs(z@y)+abs(z@(A.T@total))<1.e-12
    print('complex controls',12,'maximum absolute error',max(errors),'elapsed',perf_counter()-t)
    assert max(errors)<1e-12
if __name__=='__main__':run()
