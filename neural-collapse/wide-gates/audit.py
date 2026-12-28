import csv, math
from pathlib import Path
from collections import defaultdict
def rows(k):
    with Path(__file__).with_name('sweep_main_'+k+'.csv').open() as f:
        return list(csv.DictReader(f))
def key(x):
    return tuple(x[k] for k in ('width','seed','q','method','eps','h','burn','tail'))
runs=defaultdict(list)
for x in rows('units'):
    runs[key(x)].append(x)
assert len(runs)==184
a=[]
for k,units in runs.items():
    assert len(set(x['j'] for x in units))==len(units)==int(k[0])
    assert int(k[-1])==16384
    c=[x for x in units if x['material']=='1' and x['own']=='1']
    hits=sum(int(x['hits']) for x in c)
    if k[3]=='momentum':
        assert hits==0
        continue
    score=float(k[2])*math.sqrt(len(c)/int(k[0]))
    assert all((int(x['hits'])>0)==(score<1)==(float(k[2])<=1) for x in c)
    assert all(int(x['max_run'])==1 for x in c if int(x['hits']))
    a.append((len(c),len(c) if hits else 0,hits,int(hits>0)))
assert len(a)==92 and list(map(sum,zip(*a)))==[1722,676,179404,36]
for name in ('predictions','replay'):
    data=rows(name)
    assert len(data)==184 and set(map(key,data))==set(runs)
    assert all(int(x['fit' if name=='predictions' else 'different'])==int(name=='predictions') for x in data)
print('Passed',list(map(sum,zip(*a))))
