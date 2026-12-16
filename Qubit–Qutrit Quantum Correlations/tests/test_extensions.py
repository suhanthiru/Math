"""Cross-check the analytic reductions independently of the proof scripts."""
import numpy as np
import pytest
from scipy.linalg import expm
from flint import arb,ctx
from cqc import (X,Y,Z,I2,proj,bloch,unit,ket,random_vec,gram,fourier,info,
                 tables,reduce,MI,H,two)
from check_tri import verification as tri_identity
from check_plane import Proof,I,N,exp,one
from gibbs_plane import values,slope
from quartic import verify_scalar,generate,target,quartic
from rare import embed,primal,model
from rare_cross import objective
from rare_hessian import compare
from separable import cost,columns,exactcols

def test_tri_identity_and_all_equality_planes():
    tri_identity()
    q=np.eye(3)
    f=fourier(3)
    def delta(w):
        a,b=abs(w.T)**2
        t=a+b
        return np.divide((a-b)**2,t,out=np.zeros(3),where=t>0).sum()
    for e in q:
        for h in f.T:
            u=np.linalg.eigh(proj(e)-proj(h))[1][:,[0,2]]
            assert abs(delta(u)+delta(f.conj().T@u)-8/3)<1.e-13
            D=info(two(.5,ket(2),unit([1.,1.]),*u.T))
            assert D['gap']>.10685716
    rng=np.random.default_rng(1)
    for i in range(200):
        u=np.linalg.qr(random_vec(rng,(3,2)))[0]
        assert delta(u)+delta(f.conj().T@u)<8/3

def test_entropy_envelope():
    rng=np.random.default_rng(23634)
    h=lambda x:H(np.array([1+x,1-x])/2)
    for _ in range(200):
        a,b=rng.dirichlet([.6,.25,1.,.8,.9],size=2)
        t=(a-b)/(a+b); w=(a+b)/2
        v=np.dot(w,t*t)
        assert w@np.array([h((1+x)/2) for x in t])>=h((1-v)/2)/(1+v)-1.e-13

def test_plane_cover_rejects_bad_inputs():
    for k in [1,2]:
        for bad in [b'',b'\x00',b'\x01',b'\x02']:
            with pytest.raises(ValueError):
                Proof(k).middle(bad)
    with pytest.raises(ValueError):Proof(0)
    with pytest.raises(ValueError):one/I(-N,N)
    with pytest.raises(ValueError):exp(I(0,64*N+1))

def test_plane_integer_intervals():
    old=ctx.prec
    try:
        ctx.prec=256
        for i in (1,3,5,17,32,64,255,511,1023):
            u=one*i/16
            x=arb(i)/16
            for a,b in ((exp(u),x.exp()),(u.sqrt(),x.sqrt()),(one/u,1/x)):
                assert arb(a.a)/N<=b<=arb(a.b)/N
    finally:
        ctx.prec=old

def test_gibbs_plane_and_odds():
    # Construct the matrices by direct exponentiation and perform both measurements.
    rng=np.random.default_rng(21082)
    K=np.kron
    ops=[K(Z,I2),K(I2,Z),K(Z,Z),K(X,X),K(Y,Y)]
    for b in (np.sqrt(1/3),np.sqrt(2/3)):
        v=np.sqrt(1-b*b)
        for i in range(100):
            a,d=rng.normal(size=2)
            t=rng.uniform(.001,2.)
            r=expm(a*ops[0]+d*ops[1]+t*(b*ops[2]+v*ops[3]))
            r=r/np.trace(r)
            w=values(a,d,t,b)
            assert np.max(abs(np.array(w)-[np.trace(r@z) for z in ops]))<1.e-13
            bases=[(np.linalg.eigh((Z+j*X)/np.sqrt(2))[1],np.linalg.eigh(b*Z+j*v*X)[1]) for j in [1,-1]]
            m,n=tables(r,bases=bases)
            assert np.max(abs(m-n))<2.e-13
            odds=np.log(m[0,0]*m[1,1]/(m[0,1]*m[1,0]))
            assert abs(odds-2*np.sqrt(2)*t*slope(w,t,b))<2.e-10
            assert odds<2*np.sqrt(2)*t+2.e-12 and info(r,bases=bases)['gap']>-2.e-13

def test_quartic_jordan_sign():
    verify_scalar()
    for seed in range(74520,74550):
        data=generate(seed)
        got=quartic(*data)
        assert max(abs(got[:4]))<1.e-12 and abs(got[4]-target(*data))<1.e-12
        assert target(*data)>0

def test_rare_limit_and_curvature():
    rng=np.random.default_rng(1978)
    for i in range(10):
        y=.7*gram(random_vec(rng,(4,4)))+.3*np.eye(4)/4
        a=np.array([.26,.13,-.36]);alpha=bloch(*a)
        c=1/3; delta=1.e-6
        val,*_=primal(y,alpha,c)
        assert abs(info(embed(y,alpha,c,delta))['gap']/delta+val)<2.e-6
        b=np.kron(alpha,reduce(y)[1])
        def radial(t):return -sum(u[0] for u in objective(b+t*(y-b),alpha,c))/2
        h=.0002
        df=(radial(1+h)-radial(1-h))/(2*h)
        d2=(radial(1+h)+radial(1-h)-2*radial(1))/(h*h)
        assert abs(df-compare(y,a,c,'first')[0])<3.e-7
        assert abs(d2-compare(y,a,c,'full')[0])<3.e-6

def test_gradients_and_decimal_product_columns():
    rng=np.random.default_rng(1003)
    for c in (1/3,.56):
        v,d=rng.normal(size=(2,8))
        h=1.e-5
        der=(model(v+h*d,c)[0]-model(v-h*d,c)[0])/(2*h)
        assert abs(model(v,c)[1]@d-der)<3.e-8
    for n,k in [(3,3),(3,6),(5,4)]:
        v,d=rng.normal(size=(2,2*(n+2)*k))
        h=1.e-5;opt=(1.,.016,.11,.002)
        def g(u):return cost(u,n,k,opt)
        assert abs((g(v+h*d)[0]-g(v-h*d)[0])/(2*h)-g(v)[1]@d)<2.e-7
        a,b,m=columns(v,n,k)
        q=exactcols(v,n,k)
        assert np.max(abs(m-np.array(q['re'],float)-1j*np.array(q['im'],float)))<3.e-14
        for j in range(k):assert np.allclose(m[:,j],np.kron(a[:,j],b[:,j]))

def test_zero_qutrit_outcome_and_changes_of_rank():
    rng=np.random.default_rng(46436)
    for M in [np.eye(3),fourier(3)]:
        for j in range(3):
            B=np.kron(I2,np.delete(M,j,axis=1))
            for _ in range(20):
                r=B@gram(random_vec(rng,(4,4)))@B.conj().T
                for eps in [0.,1.e-8,1.e-5]:
                    z=(1-eps)*r+eps*np.eye(6)/6
                    assert info(z)['gap']>=-1.e-13
