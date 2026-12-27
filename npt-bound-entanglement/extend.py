"""Check the exact spectral extension from the four-copy replay. Standard library."""
from fractions import Fraction as Q
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent


def verify_margin(record):
    assert record['certificate_sha256'] == 'dce9c7ec07ccae192c37943785ef47f746e6dabfe176835b481d93673958b280'
    assert record['orbits'] == {'31':6892, '13':6892, '22':14837, '04':683, '40':683}
    assert record['blocks'] == 4893
    assert Q(record['t']) == Q(4979,10000)
    K = Q(131,1440)**4 * Q(31,180)
    assert record['L'] == 162**4 and Q(record['K']) == K
    assert record['orbits'].keys()==record['residual_L1'].keys()
    norms = [Q(x) for x in record['residual_L1'].values()]
    assert min(norms)>=0
    cost = 162**4 * K * sum(norms)
    assert cost == Q(record['cost']) < Q(186,10**14)
    nu = Q(7276831593473987963430227,633825300114114700748351602688)
    assert nu == Q(record['nu'])
    mu = 2*(nu - cost)
    assert mu == Q(record['unit_norm_squared_margin'])
    assert mu == 2*Q(record['half_norm_squared_margin'])
    return mu


def compare(s,t,mu):
    assert Q(1,3) <= s <= t <= Q(1,2)
    scale = t/s
    gaps = [(1-3*t)**j - scale*(1-3*s)**j + scale-1 for j in range(5)]
    assert gaps[:2]==[0,0] and min(gaps)>=0
    floor=1-scale*(1-mu)
    assert floor>=0
    return {'t':str(t),'scale':str(scale),'spectral_gaps':[str(x) for x in gaps],
            'unit_norm_lower_bound':str(floor)}


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    record=json.loads((BASE/'four.json').read_text())
    mu=verify_margin(record)
    s=Q(4979,10000)
    exact=s/(1-mu)
    short=Q(49791143285,10**11)
    assert s<short<exact<Q(1,2)
    detail={'source_t':str(s), 'mu':str(mu),'exact':compare(s,exact,mu),
            'rounded':compare(s,short,mu),'closed_fraction_of_gap':str((exact-s)/(Q(1,2)-s))}
    # The endpoint evaluation for diag(1,1,0) times three traceless matrix units.
    assert 2-4*Q(1,2)==0 and 2-4*Q(501,1000)<0
    print('unit norm source margin',float(mu))
    print('t* =',exact,'~= %.15f'%float(exact))
    print('rounded threshold',short,'lower bound',float(Q(detail['rounded']['unit_norm_lower_bound'])))
    print('fraction of original gap closed',float(Q(detail['closed_fraction_of_gap'])))
    (BASE/'extension.json').write_text(json.dumps(detail,indent=2)+'\n',encoding='utf8')
    print('SPECTRAL EXTENSION PASS')


if __name__=='__main__':
    main()
