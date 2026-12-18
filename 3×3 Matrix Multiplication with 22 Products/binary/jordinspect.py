from geo import *
from pathlib import Path
import struct
import sys
from collections import defaultdict
def gd(k,j):
 t=Path(f'jo{k}_{j}.bin').read_bytes()
 op={x:tuple(mul(mul(x,p),inv[x])for p in range(512))for x in GL}
 st=defaultdict(set);cnt=Counter()
 for z in struct.iter_unpack('<8H',t):
    r,b,q,*p=z
    v=(b&1)*273^(b>>1&1)*256^(b>>2)*2
    for g in GL:
        if op[g][p[j]]==v:
            st[r,b,q].add(tuple(op[g][a]for a in p))
 cnt={k:len(v)for k,v in st.items()}
 return cnt
def opts(k,j):
 v=Path(f'jd{k}_{j}.txt').read_text().splitlines()
 if not v:return
 cnt=gd(k,j)
 d=Counter();prod=[];hk=set();mh=Counter()
 for line in v:
    T,x,m=line.split();S=int(T);x=int(x)
    L=[]
    for r in range(1,16):
        u=sum(1<<p for p in bits(S^(1<<x))if dot(p,r))
        if u.bit_count()<4:L.append((r,u,u.bit_count()))
    for p in bits(int(m,16)):
        a=p&15;u=p>>4
        z=[];free=[]
        for r,s,q in L:
            b=dot(a,r)+2*dot(u,r)+4*dot(x,r)
            n=cnt.get((r,b,2),0);f=cnt.get((r,b,3),0)if q==3 else 0
            assert n+f>0
            if not(n and q==3):z.append((n+f,r,s))
            else:free.append((n+f,r,s))
        gain=0;sc=1;ls=[];ss=0
        for c,r,s in sorted(z):
            if r in span(ls):continue
            gain+=1;sc*=c;ls.append(r);ss|=s
        d[gain,len(free)]+=1
        hk.add(tuple(r for _,r,s in z))
        mh[tuple(sorted(c for c,r,s in z)[:4])]+=1
        prod.append(sc)
 print(k,j,dict(d),'max',max(prod),'sum',sum(prod),'sets',len(hk),'sizes',mh.most_common(5),flush=True)
if __name__=='__main__':
 for k in [327,331,345]:
    for j in range(5):opts(k,j)
