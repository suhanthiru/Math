import csv
from pathlib import Path
from collections import Counter
with Path(__file__).with_name('memory_main.csv').open() as f:
    rows=list(csv.DictReader(f))
counts=Counter()
periods=set()
for row in rows:
    assert int(row['initial_errors'])>0 and float(row['margin'])>0
    assert int(row['burn'])==100000 and int(row['tail'])==81920
    hits=list(map(int,row['all_hits'].split()))
    assert len(hits)==int(row['visits'])
    assert bool(hits)==(row['method']=='adamw' and row['batch']=='pulse')
    counts[row['method'],row['batch']]+=1
    if hits:
        gaps={b-a for a,b in zip(hits,hits[1:])}
        assert len(gaps)==1 and min(gaps)>0 and 0<=hits[0]<hits[-1]<81920
        periods.update(gaps)
assert len(counts)==4 and set(counts.values())=={12}
assert periods=={2606,2962,3315,3666,4016,4364}
print(counts,sorted(periods))
