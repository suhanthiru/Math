import json
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import pytest
from cqc import (I2,X,Y,Z,S,H,ket,proj,gram,bloch,unit,random_vec,reduce,info,
                 fourier,tables,two)
from line_tests import sample,tests as line_scores
from controls import onplane
from anchors import susceptibility
from check_covariance import verify
from check_grid import main as grid

def test_scalar_polynomials():
    for a,b,c,d,e,u in [(Q(5,3),-5,Q(67,35),Q(661,315),Q(145,77),Q(8,15)),
                        (Q(2,3),Q(-8,5),Q(44,105),Q(32,63),Q(36,77),Q(3,5)),
                        (Q(1,30),Q(-7,60),Q(3,35),Q(5,63),0,Q(1,2))]:
        assert 4*c*(a-2*d*u**3-3*e*u**4)-(b+3*d*u**2+4*e*u**3)**2>0

def test_fisher_pointwise_obstruction():
    t=Q(9,10)
    f=lambda a:a/(1-t*t*a)
    score=lambda x,z:f(x*x+z*z)-f(z*z)
    a,b=Q(3,25),Q(2,25)
    d,e=Q(7,10),Q(4,5)
    assert 2*score((a+b)/2,(d+e)/2)>score(a,d)+score(b,e)
    r=sum(np.kron(bloch(float(x),0.,float(z)),proj(ket(3,j))) for j,(x,z) in enumerate([(a,d),(b,e)]))/2
    assert info(r)['gap']>0.

def test_line_comparison_and_qutrit_curvatures():
    for seed in range(7142,7168):
        a,b,W,u=sample(seed,3)
        r=line_scores(a,b,W,u,n=72)
        assert r['entropy_margin']> -5.e-8
        assert r['kernel_margin']> -1.e-10
        assert r['classical_error']<1.e-10
        assert r['sum_error']<1.e-12 and r['curvature_error']<5.e-8

def test_arbitrary_mixed_terms_and_commuting_bob():
    rng=np.random.default_rng(911)
    for k in range(50):
        a=[gram(random_vec(rng,(2,1+k%2))) for _ in range(3)]
        b=[gram(random_vec(rng,(3,1+k%3))) for _ in range(2)]
        u=np.linalg.qr(random_vec(rng,(3,3)))[0]
        p=rng.dirichlet([.15,.35,.5])
        r=sum(w*np.kron(x,proj(y)) for w,x,y in zip(p,a,u.T))
        assert info(r)['gap']>-2.e-14
        for t in (0.,1.e-8,.19,.5,.997,1.):
            r=t*np.kron(a[0],b[0])+(1-t)*np.kron(a[1],b[1])
            assert info(r)['gap']>-2.e-14
    v=np.kron(bloch(0.,0.,.5),np.eye(3)/6+proj(ket(3))/2)/3
    v+=2*np.kron(bloch(.5,0.,0.),np.eye(3)/6+proj(fourier(3)[:,0])/2)/3
    assert np.linalg.eigvalsh(v).min()>0 and info(v)['gap']>0

def test_orthogonal_bound_and_tv_equality():
    rng=np.random.default_rng(83579)
    m=proj(ket(3))-proj(fourier(3)[:,0])
    a=np.linalg.eigh(m)[1]
    q,r=a[:,0],a[:,2]
    tv=lambda u,v:sum(abs(abs(u)**2-abs(v)**2))/2
    F=fourier(3)
    assert abs(tv(q,r)+tv(F.conj().T@q,F.conj().T@r)-np.sqrt(8/3))<1.e-13
    c=(2-np.sqrt(8/3))*np.log(2)-11/120
    for i in range(50):
        q,r=np.linalg.qr(random_vec(rng,(3,2)))[0].T
        p=rng.random()**3
        h=info(two(p,ket(2),unit([1,1]),q,r))
        assert h['gap']>c*p*(1-p)-1.e-14

def test_covariance_sharpness_and_cauchy():
    def measures(S,D,F):
        S=S/np.linalg.norm(S)
        b=S@S
        tr=lambda H:np.trace(H).real
        D=D-tr(b@D)*np.eye(3);F=F-tr(b@F)*np.eye(3)
        v=tr(b@D@D);u=tr(b@F@F)
        l=v-tr(S@D@S@D);k=u-tr(S@F@S@F)
        m=tr(b@D@F)+tr(S@D@S@F)
        return m,v,u,l,k
    rng=np.random.default_rng(25406)
    for _ in range(100):
        W=random_vec(rng,(3,3))
        U=fourier(3)
        m,v,u,l,k=measures(W+W.conj().T,np.diag(rng.normal(size=3)),(U*rng.normal(size=3))@U.conj().T)
        assert m*m<=(v+2*l)*(u+2*k)+1.e-12
    D=proj(ket(3))
    F=proj(fourier(3)[:,0])
    for t in [.01,.003,.001]:
        m,v,u,l,k=measures(proj(unit([0.,1.,-1.]))+t*(D+F),D,F)
        assert 2-40*t*t<(m-v)/l<2

def test_product_curvature_and_local_radius():
    rng=np.random.default_rng(1165)
    for j in range(20):
        a,b=[.6*gram(random_vec(rng,(k,k)))+.4*np.eye(k)/k for k in [2,3]]
        r=np.kron(a,b)
        vals,T=susceptibility(a,b,details=True)
        assert vals[-1]<1 and abs(vals[1])<1.e-13
        assert vals[-1]<=susceptibility(a,b,wy=True)+1.e-13
        assert max(np.linalg.norm(c) for c in reduce(T))<1.e-13
        w,V=np.linalg.eigh(r)
        K=abs(V.conj().T@T@V)**2
        d=w[:,None]-w
        inv=np.divide(np.log(w[:,None])-np.log(w),d,out=2/(w[:,None]+w),where=abs(d)>1.e-10)
        k=(K*inv).sum()
        p=sum((u*u/v).sum() for u,v in zip(tables(T),tables(r)))
        assert abs(p/k-vals[-1])<2.e-12
        h=1.e-4
        diff=sum(info(r+s*h*T)['gap'] for s in [-1.,1.])/h**2
        assert abs(diff-(k-p))<1.e-6
    a,b=reduce(onplane(.2,.0001))
    assert susceptibility(a,b)<1-1/216

def test_exact_checkers_fail_closed(tmp_path):
    original=json.loads(Path('inputs/covariance_sharp.json').read_text())
    f=tmp_path/'damaged.json'
    for change in ['coefficient','asymmetry','bad_identity','negative_psd']:
        d=json.loads(json.dumps(original))
        if change=='coefficient':d['coefficient']='5/2'
        if change=='asymmetry':d['diagonal'][0][1]+=1
        if change=='bad_identity':d['denominator']+=1
        if change=='negative_psd':d['diagonal'][0][0]=-abs(d['diagonal'][0][0])-1
        f.write_text(json.dumps(d))
        with pytest.raises(ArithmeticError):verify(f)
        with pytest.raises(ValueError):grid(f)
