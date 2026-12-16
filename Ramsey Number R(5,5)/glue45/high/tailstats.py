import tarfile,collections,re,sys,os
def parse(s):
    x=s.rstrip()[1:]; n=s[0]-63; result=[0]*n
    for j in range(1,n):
        for i in range(j):
            k=j*(j-1)//2+i
            if (x[k//6]-63)>>(5-k%6)&1:
                result[i]|=1<<j
                result[j]|=1<<i
    return result
def stats(g):
    m=[sum((r&s).bit_count() for j,s in enumerate(g) if r>>j&1)//2 for r in g]
    return (min(m),max(m),sum(m)//3)
with tarfile.open('../regular/incidence/r45extreme.tar.gz','r:gz') as f:
    for a in f:
        if not (q:=re.fullmatch('r45extreme/r45(2[0123])[.](1[0-2][0-9])[.]g6',a.name)):continue
        n,e=map(int,q.groups())
        if n==23 and e<119:continue
        rows=collections.Counter()
        md=collections.Counter();h=collections.Counter();mh=0;first=''
        for l in f.extractfile(a):
            g=parse(l);d=min(x.bit_count() for x in g);md[d]+=1
            if d>=10:
                z=stats(g);h[z]+=1
                if z[0]>=18:
                    pattern=tuple(sum(r.bit_count()==k for r in g) for k in (11,12,13))
                    rows[pattern]+=1
                if z[0]>mh:first=l.decode().strip();mh=z[0]
        print(n,e,md[10],sum(rows.values()),sorted(rows.items()),flush=True)
