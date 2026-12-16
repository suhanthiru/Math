from pathlib import Path
from collections import Counter
import tarfile
def decode(s):
    n=ord(s[0])-63
    rows=[0]*n
    b=''.join(format(ord(c)-63,'06b') for c in s[1:])
    for j in range(n):
        for i in range(j):
            if b[j*(j-1)//2+i]=='1':
                rows[j]|=1<<i
                rows[i]|=1<<j
    return rows
def triangles(r):
    return [sum((r[i]&r[j]).bit_count() for j in range(len(r)) if r[i]>>j&1)//2 for i in range(len(r))]
def prepare():
    take={'r4520.100','r4521.106','r4521.107','r4522.114','r4523.122','r4523.121'}
    with tarfile.open('../regular/incidence/r45extreme.tar.gz','r|gz') as z:
        for obj in z:
            if not obj.isfile() or Path(obj.name).stem not in take:continue
            vals=z.extractfile(obj).read().decode('ascii').splitlines()
            name=Path(obj.name).stem
            selected=[];dist=Counter()
            for line in vals:
                g=decode(line)
                ds=[t.bit_count() for t in g]
                assert sum(ds)==2*int(name.split('.')[1])
                if min(ds)>=10:
                    selected.append(line)
                    dist[tuple(sorted(d for d in ds if d>10))]+=1
                    if len(g)==20:print('20 graph',line,g,'triangles',triangles(g))
            print(name,len(vals),len(selected),dist.most_common(10),flush=True)
            Path(name+'.g6').write_text(''.join(s+'\n' for s in selected),encoding='ascii',newline='\n')
    print('24 stats')
    f=Path('../../upper/r45_24.g6')
    accepted=[];dist=Counter()
    for line in f.read_text().splitlines():
        g=decode(line)
        ds=[t.bit_count() for t in g]
        if min(ds)>=10:
            accepted.append(line)
            dist[sum(ds)//2]+=1
    print('24',len(accepted),sorted(dist.items()))
    Path('r4524.g6').write_text(''.join(s+'\n' for s in accepted),encoding='ascii',newline='\n')
if __name__=='__main__':prepare()
