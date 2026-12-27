"""Exact signed combination of two *aligned* dual certificates.

Do not infer positivity by subtracting scalar lower bounds. The proof
checks positivity of the joint multipliers after subtraction.
"""
import json
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from hashlib import sha256
import lzma
import numpy as np
from flint import fmpz_mat
import check_four as v
from extend import verify_margin

BASE=Path(__file__).resolve().parent
OTHER='331c0d1a5e5bdb0ac0841ac37c3c85f420a74f3e20b15f95dd8e687ab9ab2c07'
A=Q(2489,5000)
S=Q(4979,10000)
G=Q(100000,7866333)


def second():
    src=v.SOURCE.with_name('cert_k4_d3_t2489_5000.pkl.xz')
    assert sha256(src.read_bytes()).hexdigest()==OTHER
    with lzma.open(src) as f:
        e=v.Loader(f).load()
    assert (e['k'],e['d'],Q(e['t']))==(4,3,A)
    return e


def test_psd(c,e):
    assert c['modules']==e['modules']
    assert len(c['blocks'])==len(e['blocks'])==4893
    for index,(b,a) in enumerate(zip(c['blocks'],e['blocks'])):
        assert b['rows']==a['rows'] and b['modules']==a['modules']
        assert b['Wden']==a['Wden'] and np.array_equal(b['W'],a['W'])
        assert b['Zint'].shape==a['Zint'].shape
        d=lcm(b['zden'],a['zden'])
        Z=(G.denominator*(d//b['zden']))*b['Zint']-(G.numerator*(d//a['zden']))*a['Zint']
        assert np.array_equal(Z,Z.T)
        pol=fmpz_mat(Z.tolist()).charpoly()
        n=len(Z)
        assert all((-1)**i*pol[n-i]>=0 for i in range(n+1)),index
    v.log('All 4893 signed block differences PSD at gamma =',G)


def compare(t,mu):
    scale=t/(S-G*A)
    gaps=[(1-3*t)**j-1-scale*((1-3*S)**j-1-G*((1-3*A)**j-1))
          for j in range(5)]
    assert gaps[:2]==[0,0] and min(gaps[2:])>0
    floor=1-scale*(1-G-mu)
    assert floor>=0
    return {'t':str(t),'scale':str(scale),'spectral_gaps':list(map(str,gaps)),
            'unit_norm_lower_bound':str(floor)}


def finish(c,e):
    first=json.loads((BASE/'four.json').read_text())
    near=json.loads((BASE/'neighbor.json').read_text())
    assert Q(c['nu'])==Q(first['nu']) and Q(e['nu'])==Q(near['nu'])
    assert near['certificate_sha256']==OTHER and Q(near['t'])==A
    assert first['orbits']==near['orbits'] and near['residual_L1'].keys()==near['orbits'].keys()
    norms=[Q(x) for x in near['residual_L1'].values()]
    assert min(norms)>=0
    cost=162**4*Q(131,1440)**4*Q(31,180)*sum(norms)
    assert cost==Q(near['cost'])<Q(28,10**14)
    mu=verify_margin(first)-2*G*(Q(e['nu'])+cost)
    assert 0<mu<1-G
    exact=(S-G*A)/(1-G-mu)
    rounded=Q(4979122768,10**10)
    assert S<rounded<exact<Q(1,2)
    info={'gamma':str(G),'signed_margin':str(mu),'exact':compare(exact,mu),
          'rounded':compare(rounded,mu),'closed_fraction_of_gap':str((exact-S)/(Q(1,2)-S))}
    v.log('t ~= %.15f'%float(exact),'rounded',rounded,'lower bound',
          float(Q(info['rounded']['unit_norm_lower_bound'])))
    (BASE/'combined.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf8')
    v.log('SIGNED CERTIFICATE PASS')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    primary,other=v.data(),second()
    test_psd(primary,other)
    finish(primary,other)
