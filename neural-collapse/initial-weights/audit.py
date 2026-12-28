import csv,math,itertools
from pathlib import Path
def rows(name):
    with Path(__file__).with_name(name).open() as f:
        return list(csv.DictReader(f))
def key(x):return x['orientation'],float(x['alpha'])
targets={key(x):x for x in rows('thresholds.csv')}
records=rows('weights.csv')
assert len(records)==384 and {(*key(x),int(x['seed'])) for x in records}==set(itertools.product('AB',[.25,.0625,.015625],range(8650,8714)))
scores=[0]*4
kept=0
for row in records:
    o,a=key(row)
    t=targets[o,a]
    assert row['method']=='adamw' and float(row['h'])==.01
    initial,end=([float(y) for y in row[k].split()][::5] for k in ('initial','end'))
    assert len(initial)==len(end)==17
    norm=math.hypot(*end)
    assert norm<.001 or norm>.1
    actual=norm>.1
    kept+=actual
    first=initial[0] if o=='A' else sum(initial[:9])/3
    second=(2*initial[14]-initial[15]-initial[16])/math.sqrt(6)
    effective=(first+second)/a
    assert (effective>float(t['lo']))==(effective>float(t['hi']))
    choices=itertools.product(['formal','finite'],[float(row['kappa']),effective])
    for i,(center,x) in enumerate(choices):
        scores[i]+=int((x>float(t[center]))==actual)
print('retained',kept,'of',len(records),'matches',scores)
assert kept==178 and scores[0]==178 and scores[-1]==384
