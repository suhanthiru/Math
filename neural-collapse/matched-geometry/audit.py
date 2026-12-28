import numpy as np,csv
from pathlib import Path
with Path(__file__).with_name('pairs.csv').open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==48
for width,d,first,count in [(10,6,9100,16),(59,9,9400,8)]:
    results=[]
    for seed in range(first,first+count):
        a,b=sorted([r for r in rows if int(r['width'])==width and int(r['seed'])==seed],key=lambda r:r['method'])
        assert (a['method'],b['method'])==('adamw','sgd')
        assert a['inputs']==b['inputs'] and a['initial']==b['initial']
        def measure(r):
            x=np.fromstring(r['inputs'],sep=' ').reshape(6,d)
            t=np.fromstring(r['end'],sep=' ').reshape(d+3,width)
            h=np.maximum(x@t[:d],0)
            centers=h.reshape(3,2,width).mean(axis=1)
            scatter=((h-centers.repeat(2,axis=0))**2).sum()/(2*((centers-centers.mean(axis=0))**2).sum())
            z=h@t[d:].T
            assert (z.argmax(axis=1)==np.arange(3).repeat(2)).all()
            p=np.exp(z-z.max(axis=1,keepdims=True))
            return scatter,p/p.sum(axis=1,keepdims=True)
        ra,pa=measure(a)
        rs,ps=measure(b)
        results.append([ra,rs,np.abs(pa-ps).max()])
        assert (ra<rs if width==10 else ra>rs)
    print(width,count,np.min(results,axis=0),np.max(results,axis=0))
