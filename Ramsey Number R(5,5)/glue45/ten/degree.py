from extract import *
import sys
def rows(f,ds):
    for line in f:
        r=decode(line.strip())
        s=tuple(sorted(x.bit_count() for x in r))
        if min(s)>=10:ds[s.count(11),s.count(12),s.count(13)]+=1
def main():
    with tarfile.open('../regular/incidence/r45extreme.tar.gz','r|gz') as z:
        for obj in z:
            if not obj.isfile():continue
            name=Path(obj.name).stem
            a=name.split('.')
            if len(a)!=2:continue
            order=int(a[0][3:]);e=int(a[1])
            if order==20 and e==100:
                raw=z.extractfile(obj).read()
                g=decode(raw.decode('ascii').strip());Path('max20.g6').write_bytes(raw)
                print('20 e100 unique graph',raw,'degrees',sorted(x.bit_count() for x in g),flush=True)
            if order<21 or e<5*order:continue
            ds=Counter()
            rows((line.decode('ascii') for line in z.extractfile(obj)),ds)
            print(order,e,sum(ds.values()),sorted(ds.items()),flush=True)
if __name__=='__main__':main()
