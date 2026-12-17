from pathlib import Path
from collections import Counter,defaultdict
for f in sorted(Path().glob('r45??.???.raw')):
    n=int(f.name[3:5])
    stats=Counter();stat9=Counter()
    for row in f.read_bytes().splitlines():
        d=[0]*n
        for j in range(1,n):
            for i in range(j):
                k=j*(j-1)//2+i
                if (row[1+k//6]-63)>>(5-k%6)&1:
                    d[i]+=1;d[j]+=1
        stats[min(d)]+=1
        if min(d)>=9:stat9[(d.count(9),sum(max(0,x-10) for x in d),max(d))]+=1
    print(f.name,sorted(stats.items()),sum(stat9.values()),min(stat9,default=None),max(stat9,default=None))
