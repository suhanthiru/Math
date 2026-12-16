"""Check the inverse from ternary probabilities and stress all five inequalities.
These floating point checks are independent of the integer proof.
"""
import numpy as np
from mpmath import mp
from one_label import KINDS, construct

def recompute(k,s,y,w):
    # Orthonormal signals diagonalize all input matrices. Evaluate measured
    # divergences on all three cells without the reduction to a singleton.
    assert abs(mp.fdot(y,w,conjugate=True)) < mp.mpf("1e-50")
    for z in [y,w]: assert abs(mp.norm(z)-1)<mp.mpf("1e-50")
    def measure(z,j,r):
        if r==0: return abs(z[j])**2
        val = abs(sum(x*mp.exp(-2j*mp.pi*j*i/3) for i,x in enumerate(z)))**2/3
        return val if val > mp.mpf("1e-170") else 0
    def one(a,b):
        def kl(x,y): return x*mp.log(x/y) if x else 0
        x=s*a+(1-s)*b
        z=s*s*a+(1-s*s)*b
        if k=="label": return s*kl(a,x)+(1-s)*kl(b,x)
        if k=="relative": return kl(x,z)
        if k=="hellinger": return (mp.sqrt(x)-mp.sqrt(z))**2
        return (a-b)**2/x if x else 0
    denom=one(1,0)+one(0,1)
    return [mp.fsum(one(measure(y,j,r),measure(w,j,r)) for j in range(3))/denom
            for r in (0,1)]

def corners():
    mp.dps=195
    count, err, rare=0,0,1
    for k in KINDS:
        for u,v in (("0","0"),("1","0"),("0","1"),("0",".37"),(".9","0"),
                    (".31","1"),("1",".15"),(".62",".73"),(".78",".79"),
                    (".0008",".0003")):
            s,y,w,_=construct(k,u,v,12)
            with mp.workdps(195+max(0,int(-mp.log10(1-s)))):
                obs=recompute(k,s,y,w)
            e=max(abs(a-mp.mpf(b)) for a,b in zip(obs,[u,v]))
            count+=1
            err=max(e,err)
            rare=min(rare,s)
            assert e<mp.mpf("1e-11"),(k,s,u,v,obs)
        for u,v in [("1","1"),(".8",".8"),("1",".34"),("-.01",".3")]:
            try: construct(k,u,v)
            except ValueError: pass
            else: raise AssertionError((u,v))
    print("independent inverse evaluations",count,"max error",mp.nstr(err,6),
          "smallest prior",mp.nstr(rare,6))

def stress():
    rng=np.random.default_rng(383940)
    U=np.exp(2j*np.pi*np.outer(np.arange(3),np.arange(3))/3)/np.sqrt(3)
    def rand(n=3):return rng.normal(size=(3,n))+1j*rng.normal(size=(3,n))
    def state():
        z=rand()
        return z@z.conj().T/np.linalg.norm(z)**2
    def fn(A,f):
        d,V=np.linalg.eigh(A)
        return (V*f(d))@V.conj().T
    def ent(A):return -np.trace(A@fn(A,np.log)).real
    def hc(a):return -a@np.log(a)
    N=2000
    margins=np.full(5,np.inf)
    skew=1.
    for _ in range(N):
        P,T=state(),state()
        s=rng.uniform(.02,.98)
        B=s*P+(1-s)*T
        H=P-T
        d,V=np.linalg.eigh(B)
        Y=V.conj().T@H@V
        x,y=np.meshgrid(d,d)
        M=np.diag(d)
        ok=x!=y
        M[ok]=(x[ok]-y[ok])/(np.log(x[ok])-np.log(y[ok]))
        den=np.array([ent(B)-s*ent(P)-(1-s)*ent(T),
            np.trace(P@(fn(P,np.log)-fn(T,np.log))).real,
            np.linalg.norm(fn(P,np.sqrt)-fn(T,np.sqrt))**2,
            np.sum(abs(Y)**2/M),
            np.sum(4*abs(Y)**2/(np.sqrt(x)+np.sqrt(y))**2)])
        z=[]
        for R in (np.eye(3),U):
            p,t,b,h=[(R.conj().T@A@R).diagonal().real for A in (P,T,B,H)]
            j=np.sum(h*h/b)
            z.append(np.array([hc(b)-s*hc(p)-(1-s)*hc(t),
                       p@np.log(p/t),np.sum((np.sqrt(p)-np.sqrt(t))**2),j,j])/den)
        u,v=z
        margins=np.minimum(margins,np.arccos(np.sqrt(u))+np.arccos(np.sqrt(v))
                                        -np.arccos(1/np.sqrt(3)))
        D=V.conj().T@((U*(h/b))@U.conj().T)@V
        g=1-np.sum(abs(D)**2*M)/j
        assert -1e-11<g<1
        c=g if g>2/3 else 3*g/(np.sqrt(1-g)+np.sqrt(2*g))**2
        skew=min(skew,1-v[3]-c*u[3])
    assert np.all(margins>0) and skew>0
    print("random mixed pairs",N,"minimum angular margins",margins)
    print("minimum normalized skew margin",skew)

if __name__=="__main__":
    corners()
    stress()
