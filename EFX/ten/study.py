from collections import Counter
from pathlib import Path
import json,sys
def pairs(mask):
    return tuple(g for g in range(10) if (1<<g)&mask)
def study(path):
    d=json.loads(Path(path).read_text());print(path)
    cuts=d['cuts'];p=d['prefix']
    print(len(d['menu']),len(cuts),len(set((i,tuple(sorted((a,b) for _,a,b in c))) for i,c in cuts)))
    print('rows',Counter(i for i,c in cuts),'length',Counter(len(c) for i,c in cuts))
    print('weights',Counter(max(w for w,a,b in c) for i,c in cuts).most_common(8))
    print('shapes',Counter(tuple(sorted((a.count(str(i)) for i in range(4)))) for a in d['menu']))
    print('types',Counter((a.bit_count(),b.bit_count()) for i,c in cuts for w,a,b in c).most_common(10))
    print('singletons',Counter((a.bit_count()+b.bit_count()) for i,c in cuts for w,a,b in c).most_common(10))
    print('sources',Counter(tuple(sorted(a[:2])) for a in d['menu']).most_common(6))
    print('example',cuts[-2:])
for file in sys.argv[1:]:study(file)
