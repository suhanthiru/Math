import numpy as np
from scipy.integrate import quad
from cqc import Z,X,ket,proj,unit,info,MI,random_vec,gram,reduce,two,bloch
from four_tables import (four,lower,post,example,transpose_a,stress,C,
                         test_four as four_bound)

def test_noncommuting_collinear():
    y=example()
    p=four(y)
    a=reduce(y)[0]
    assert abs(np.trace(a@X)-9/(20*np.sqrt(2)))<1.e-13
    assert abs(np.trace(a@Z)-9/(20*np.sqrt(2)))<1.e-13
    assert abs(np.linalg.eigvalsh(transpose_a(y))[0]-1/60+9*np.sqrt(3)/40)<1.e-12
    for first,second in p:
        assert np.max(abs(first-second))<1.e-13
    g=info(y)
    assert min(g['q'],g['r'])>0
    assert 0<four_bound(p)['bound']<g['gap']
    assert np.linalg.eigvalsh(y)[0]>.016

def test_piecewise_integration():
    rng=np.random.default_rng(978)
    for i in range(24):
        a,b=four(gram(random_vec(rng,(6,i%6+1))))
        u,v=post(a[0]),post(b[0])
        def stop(uv,t):
            p,q=uv
            return p@np.maximum(q-t,0.)-max(p@q-t,0.)
        def integrand(t):
            f,g=stop(u,t),stop(v,t)
            return max(f,g,(f+g)/C)/(1-t*t)
        pts=np.r_[u[1],v[1],u[0]@u[1]]
        r=quad(integrand,-1,1,points=pts,epsabs=1.e-11,limit=300)[0]
        assert abs(r-lower(u,v))<3.e-8
        assert lower(u,v)>=max(MI(a[0]),MI(b[0]),(MI(a[0])+MI(b[0]))/C)-1.e-11
    a=(np.array([.4,.6]),np.array([-1.,1.]))
    from cqc import H
    assert abs(lower(a,a)-H(a[0])*2/C)<1.e-14

def test_collinear_products_with_arbitrary_marginal_biases():
    rng=np.random.default_rng(6865)
    for i in range(100):
        a,b=unit(random_vec(rng,(2,))),unit(random_vec(rng,(2,)))
        if i==0:a,b=ket(2),unit([1.,1.])
        if i in [1,2]:a,b=ket(2),ket(2,1)
        u,v=unit(random_vec(rng,(3,))),unit(random_vec(rng,(3,)))
        if i==2:u,v=ket(3),ket(3,2)
        y=two(rng.uniform(),a,b,u,v)
        g=four_bound(four(y))['bound']
        assert -3.e-13<g<info(y)['gap']+3.e-13

def test_four_bound_vs_actual_crossed():
    r=stress(np.random.default_rng(228),120)
    assert r['min_slack']>-1.e-12 and r['min_crossed_slack']>-1.e-12
