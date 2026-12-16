"""Random diagnostics supplement the proof. No tolerances enter the proof."""
import numpy as np
import pytest
from cqc import I2,X,Y,Z,reduce,bloch,gram,proj,unit,info,random_vec,fourier,tables
from marginal_bound import minimum,A,T,f

def test_boundaries():
    for signs in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        for a,b,c in [(0,0,0),(.6,0,.8),(0,.2,.8),(.5,0,.5),(.4,.34,.4),
                      (.518629821466711,0,.518629821466711),(.2,.0,.3)]:
            x,z=a*signs[0],c*signs[1]
            m=minimum(x,b,z)
            rho=m.attain()
            assert np.linalg.eigvalsh(rho).min()>-1.e-13
            assert np.max(abs(reduce(rho)[0]-bloch(x,b,z)))<2.e-13
            assert abs(m.gap-info(rho)['gap'])<2.e-13
    assert abs(minimum(.518629821466711,0,.518629821466711).gap+.01619354058275552)<1.e-14
    assert abs(minimum(.5,0,.5).gap+.015027577977984)<1.e-14
    assert minimum(.4,.34,.4).gap==0.
    with pytest.raises(ValueError): minimum(.65,.7,.4)

def test_random_fixed_marginal():
    rng=np.random.default_rng(8952134)
    for j in range(320):
        x,y,z=unit(rng.normal(size=3))*rng.uniform(.04,.999)
        m=minimum(x,y,z)
        r=m.attain()
        assert np.max(abs(reduce(r)[0]-bloch(x,y,z)))<1.e-12
        assert abs(m.gap-info(r)['gap'])<2.e-12
        assert m.gap>=-.0161935405828 and m.gap<1.e-12
        if abs(y)>.3239828951033: assert m.gap==0.
        s=x*x+z*z
        L=abs(x)+abs(z)
        for w in np.linspace(s,min(L*L,1-y*y),17):
            d=np.sqrt(max(0.,2*w-L*L))
            g=f(np.sqrt(w+y*y))-f((L+d)/2)-f((L-d)/2)-f(np.sqrt(s+y*y))+f(x)+f(z)
            assert m.gap<=g+3.e-13

def test_supporting_plane():
    rng=np.random.default_rng(821453)
    for _ in range(3600):
        x,y,z=unit(rng.normal(size=3))*rng.uniform(.001,.999999)
        x,z=abs(x),abs(z)
        a,b,c=unit(rng.normal(size=3))*rng.uniform(.01,1.)
        t=T(x*x+y*y+z*z)
        e=A(x,z)
        p=x*e-np.arctanh(x)
        def k(x,y,z): return f(np.linalg.norm([x,y,z]))-f(x)-f(z)
        L=k(a,b,c)-k(x,y,z)-(a-x)*(t*x-np.arctanh(x))-(b-y)*t*y-(c-z)*(t*z-np.arctanh(z))
        assert L>=p*(abs(a)+abs(c)-a-c)+.5*(t-e)*((a-x)**2+(c-z)**2)-1.e-12

def test_arbitrary_measurements():
    rng=np.random.default_rng(9236)
    for n in [2,3,4,6]:
        for k in [1,2,n,2*n]:
            for j in range(15):
                r=gram(random_vec(rng,(2*n,k)))
                alpha=reduce(r)[0]
                x,y,z=[np.vdot(m,alpha).real for m in (X,Y,Z)]
                B=[np.linalg.qr(random_vec(rng,(n,n)))[0] for _ in range(2)]
                g=info(r,bases=[(I2,B[0]),(fourier(2),B[1])])['gap']
                assert g>minimum(x,y,z).gap-1.e-12

def test_filtered_application():
    M=np.kron([[2,0],[1+1j,2]],np.eye(3))
    v=unit([1,0,0,0,1,0])
    r=M@(proj(v)/3+np.eye(6)/9)@M.conj().T/5
    a,b=reduce(r)
    assert np.max(abs(a-bloch(.4,.4,-.2)))<1.e-13
    assert np.linalg.eigvalsh(r).min()>0.
    assert np.linalg.eigvalsh(r.reshape(2,3,2,3).transpose(2,1,0,3).reshape(6,6)).min()<0.
    s,t=[p.sum(0) for p in tables(r)]
    assert np.allclose(s,np.array([19,16,10])/45)
    assert np.allclose(sorted(t),np.array([28-2*np.sqrt(3),28+2*np.sqrt(3),34])/90)
    assert info(r)['gap']>0.
