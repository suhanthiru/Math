"""Check the first step independently with Arb. Run from dense with python-flint."""
import csv
from flint import arb, ctx
ctx.prec=180
def rows(name):
    with open('logs/'+name+'.csv') as f:
        yield from csv.DictReader(f)
def index(name):
    data=list(rows(name))
    d={int(r['seed']):r for r in data}
    assert len(data)==512 and set(d)==set(range(31000,31512))
    return d
a=index('hb_cohort_plain')
b=index('hb_cohort_plain_second')
starts=index('hb_cohort_starts')
assert all(a[i]['kind']==b[i]['kind'] for i in a)
assert sum(r['kind']=='private' for r in a.values())==89
assert sum(int(r['binary']) for r in a.values())==91
assert {i for i in a if (a[i]['kind']=='private')!=bool(int(a[i]['binary']))}=={31105,31193}
for i,k in [(31105,1),(31193,2)]:
    w=[arb(starts[i]['w'+str(j)]) for j in range(36)]
    def pre(j,l):
        return w[9*k+l]+w[9*k+3*j+l]
    def grad(j):
        z=[pre(j,l) for l in range(3)]
        assert all(t>0 or t<0 for t in z)
        e=[sum(w[27+3*l+c]*z[l] for l in range(3) if z[l]>0).exp() for c in range(3)]
        return [sum(w[27+3*l+c]*(e[c]/sum(e)-int(c==k)) for c in range(3))/6 if z[l]>0 else arb(0) for l in range(3)]
    g={j:grad(j) for j in (1,2)}
    values=[arb(9)/20*pre(j,l)-arb(11)/4*(g[1][l]+g[2][l]+g[j][l]) for j in (1,2) for l in range(3)]
    assert all(t<0 for t in values)
    print(i,k,max(values))
