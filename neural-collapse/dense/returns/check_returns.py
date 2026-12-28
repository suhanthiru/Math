import csv, math
from pathlib import Path
root=Path(__file__).parent
def rows(path):
    with path.open() as f:
        yield from csv.DictReader(f)
def key(r):
    return r['seed'],r['column'],float(r['cut'])
events={key(r):r for f in root.glob('lateobs_*_events.csv') for r in rows(f)}
pred={key(r):r for r in rows(root/'late_refine.csv')}
starts={(r['seed'],r['column']):r for r in rows(root/'late_forecast.csv')}
assert len(events)==24 and events.keys()==pred.keys()
errors={}
for k,row in events.items():
    c=k[2]
    step=int(row['step'])
    a=starts[k[:2]]
    x=float(a['log2norm'])
    raw=800000+max(0,1+math.floor((math.log2(c)-x)/math.log2(float(a['r']))))
    assert float(row['below'])<=c<float(row['above'])
    assert raw==int(pred[k]['raw'])
    assert step==int(pred[k]['reduced'])
    if step>800000:
        errors.setdefault(c,[]).append((step-raw,step-int(pred[k]['quadratic'])))
assert sum(map(len,errors.values()))==22
print(errors)
