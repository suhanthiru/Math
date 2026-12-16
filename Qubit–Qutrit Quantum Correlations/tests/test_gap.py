from pathlib import Path
import json
import mpmath as mp
import numpy as np
import pytest
from flint import ctx
from cqc import (I2,X,Y,Z,H,S,MI,reduce,gram,basis,fourier,proj,unit,tables,
                 ket,info,random_vec,pack,bloch,two)
from controls import published33,published24,onplane,crossed
from control5 import build,certificate
from search import grad
from independent import mi,gram_from_decimal
from interval_gram import evaluate
from dual import joint_excess

def test_entropy_boundary():
    assert H(np.array([0.,1.]))==0
    assert H(np.array([1.e-275,1.]))>6.e-273
    assert H(np.array([-.5e-15,1.]))==0
    with pytest.raises(ValueError):H(np.array([-.1,1.1]))
    with pytest.raises(ValueError):info(np.eye(6))
    with pytest.raises(ValueError):info(np.array([[1.,.4],[0.,0.]]))
    assert MI(np.array([[1.,0.,0.],[0.,0.,0.]]))==0

@pytest.mark.parametrize("m,n",[(2,2),(2,3),(3,3),(2,4),(2,5)])
def test_product_and_basis(m,n):
    rng=np.random.default_rng(2391+n)
    F=basis(m,n)
    np.testing.assert_allclose(abs(F)**2,1/(m*n),atol=2.e-15)
    np.testing.assert_allclose(F.conj().T@F,np.eye(m*n),atol=3.e-15)
    a,b=[gram(random_vec(rng,(r,r))) for r in [m,n]]
    r=np.kron(a,b)
    aa,bb=reduce(r,m)
    np.testing.assert_allclose(a,aa,atol=1.e-14)
    np.testing.assert_allclose(b,bb,atol=1.e-14)
    assert max(abs(v) for v in info(r,m).values())<3.e-14
    for p in tables(r,m):
        assert p.shape==(m,n)
        np.testing.assert_allclose(p,np.outer(p.sum(1),p.sum(0)),atol=1.e-14)

def test_covariance_under_basis_changes():
    rng=np.random.default_rng(107843)
    for _ in range(10):
        A,B=[np.linalg.qr(random_vec(rng,(r,r)))[0] for r in [2,3]]
        def change(M):
            n=len(M)
            return M[:,rng.permutation(n)]*np.exp(2j*np.pi*rng.random(n))
        choices=[(change(A),change(B)),(change(A@fourier(2)),change(B@fourier(3)))]
        for a,b in zip(*choices):
            np.testing.assert_allclose(abs(a.conj().T@b)**2,1/len(a),atol=3.e-15)
        v=gram(random_vec(rng,(6,4)))
        U=np.kron(A,B)
        actual=info(U@v@U.conj().T,bases=choices)
        expected=info(v)
        assert max(abs(actual[k]-expected[k]) for k in actual)<2.e-14

def test_pure_and_equality():
    for n in (2,3):
        psi=unit(np.kron(ket(2),ket(n))+np.kron(ket(2,1),ket(n,1)))
        h=info(proj(psi))
        assert abs(h['quant']-2*np.log(2))<2.e-14
        assert abs(h['q']-np.log(2))<2.e-14
        assert abs(h['gap'])<1.e-14 if n==2 else h['gap']>.1
    r=two(.27,ket(2),ket(2,1),ket(3),unit([0.,1.,1.j]))
    assert abs(info(r)['gap'])<2.e-14
    assert abs(info(r)['r'])<2.e-14
    A=unit([1.,1j]); B=unit([1.,-1j])
    assert info(two(.5,A,B,ket(3),ket(3,1)))['gap']>.69

def test_published_negative_controls():
    assert abs(info(published33(),3)['gap']+.0139252858373)<1.e-12
    assert -.015028<info(published24())['gap']<-.015027
    a=build()
    q,m,g=certificate(192)
    actual=info(a)
    for x,y in zip([q,m,m,g],actual.values()): assert abs(float(x)-y)<1.e-13
    assert np.linalg.eigvalsh(build(1.e-5)).min()>.99e-6
    assert -.000692<info(build(1.e-5))['gap']<-.000691

def test_crossed_obstruction_and_radius_example():
    for t in (.2,.0001):
        d=crossed(onplane(.2,t))
        assert d['gap']>1.e-11 and d['crossed1']< -1.e-12 and d['crossed2']< -1.e-12
        assert abs(d['lossZ'])+abs(d['lossX'])<1.e-13
    assert abs(crossed(onplane())['gap']-.00118560538316624)<2.e-14

@pytest.mark.parametrize("n,k",[(3,2),(3,4),(3,6),(5,10)])
def test_gradient(n,k):
    rng=np.random.default_rng(91943+k)
    v=pack(unit(random_vec(rng,(2*n,k))))
    r=gram((v[:len(v)//2]+1j*v[len(v)//2:]).reshape(2*n,-1))
    assert abs(info(r)['gap']-grad(v,n)[0])<2.e-14
    for opt in [(),(.985,.6,.35,.2)]:
        g=grad(v,n,*opt)[1]
        assert abs(g@v)<1.e-13
        for j in range(3):
            d=unit(rng.normal(size=len(v)))
            t=5.e-6
            h=(grad(v+d*t,n,*opt)[0]-grad(v-d*t,n,*opt)[0])/(2*t)
            assert abs(g@d-h)<3.e-7

def test_independent_implementations():
    ctx.prec=256
    mp.mp.dps=85
    data=json.loads(Path("inputs/factors.json").read_text(),parse_float=str)
    for row in data.values():
        ref=mi(gram_from_decimal(row['factor']),dps=85)
        p=evaluate(row['factor'])
        assert p[-1]>0
        for b,v in zip(p,ref):
            assert abs(mp.mpf(b.mid().str(48,radius=False))-v)<mp.mpf('1.e-44')

def test_variational_bound_and_control():
    rng=np.random.default_rng(121)
    for _ in range(10):
        r=gram(random_vec(rng,(6,10)))
        h,u=joint_excess(r)
        assert h>=-info(r)['gap']-1.e-12
        assert h<=-info(u)['gap']+1.e-12
    c=build(1.e-5)
    h,_=joint_excess(c,5)
    assert h>=-info(c)['gap']-1.e-12
