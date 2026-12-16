"""Check a list of masks by the raw ordered-slot definition.  Run after exact.py."""
from fractions import Fraction as R
from itertools import combinations, permutations
from math import comb
from functools import cache
from pathlib import Path
import json, os, struct, sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from exact import inputs,src,D,F,C,T,wc,zc
sys.path.insert(0,str(src))
cwd=Path.cwd()
os.chdir(src)
from spot import direct, weights, encode, decode, triples
import spot,zlib
os.chdir(cwd)
if not __debug__:raise RuntimeError("Assertions required")

def prepare(data):
    groups={}
    for k,label in [(6,'hessian'),(4,'mixed4'),(2,'mixed2')]:
        for j,z,q in data[label]:
            t=j if k==6 else (1<<j)-1
            groups.setdefault((k,t),[]).append((z,q))
    return groups
@cache
def orbit(k,j):
    return len({encode(decode(j),p) for p in permutations(range(k))})
def direct_terms(h,data,groups):
    E=decode(h)
    def e(i,j,k):return int(frozenset((i,j,k)) in E)
    wb=ws=0
    total={k:[0,0] for k in [6,4,2]}
    for p in permutations(range(7)):
        w=weights[encode(E,p[:5])][0]
        w+=data['delta'][str(w)]
        ws+=w
        wb+=w*e(p[0],p[5],p[6])
        for k in total:
            roots=p[:k]
            j=encode(E,roots)
            if (k,j) not in groups:continue
            def coordinates(start):
                u=p[start]
                if k==2:
                    a,b=roots
                    v=p[start+1]
                    f=e(a,b,u)+2*e(a,b,v)+4*e(a,u,v)+8*e(b,u,v)
                else:
                    f=sum(e(roots[i],roots[r],u)<<(comb(r,2)+i) for r in range(k) for i in range(r))
                return roots+(u,),tuple(range(k))+(k+f,)
            if k==6:X=Y=(roots,tuple(range(k)))
            else:
                X=coordinates(k)
                Y=coordinates((k+6)//2)
            def lookup(t):
                vs,indices=t
                return list(zip(vs,indices))
            xy=[(i,l) for a,i in lookup(X) for b,l in lookup(Y) if e(a,b,p[-1])]
            x,y=X[1],Y[1]
            for z,q in groups[(k,j)]:
                a=q*orbit(k,j)
                total[k][0]+=a*sum(z[i]*z[l] for i,l in xy)
                total[k][1]+=a*sum(z[i] for i in x)*sum(z[l] for l in y)
    assert wb%48==ws%48==0
    for k in [4,2]: assert all(a%2==0 for a in total[k])
    return (wb//48,ws//48,*total[6],*(a//2 for k in (4,2) for a in total[k]))
def verify(file,hosts):
    sh,_,_=inputs(file)
    data=json.loads(file.read_bytes())
    moved='factors_sha256' in data
    if moved:
        assert data['shift']==[0,0,0]
        packed=file.with_suffix('.z').read_bytes()
        import hashlib
        assert hashlib.sha256(packed).hexdigest()==data['factors_sha256']
        raw=zlib.decompress(packed)
        offset=40960;at=0
        spot.D*=10**6;spot.S*=1000
        for _ in range(26):
            k,s,n,r=struct.unpack_from("<4i",spot.data,offset);offset+=16
            masks=struct.unpack_from('<%di'%n,spot.data,offset);offset+=4*n
            for h in masks:
                v=struct.unpack_from('<%di'%r,spot.data,offset);offset+=4*r
                width=data.get('width',4)
                dx=struct.unpack_from('<%d%s'%(r,{4:'i',8:'q'}[width]),raw,at);at+=width*r
                row=tuple(1000*x+y for x,y in zip(v,dx))
                for f in {encode(decode(h),tuple(range(k))+p) for p in permutations(range(k,(7+k)//2))}:
                    scale,old=spot.lookup[k][f]
                    assert v==old
                    spot.lookup[k][f]=(scale,row)
        assert offset==len(spot.data) and at==len(raw)
    groups=prepare(data)
    records={}
    with (src/'hosts.txt').open(encoding='ascii') as f,(src/'moments.bin').open('rb') as a,(here/'mixed.bin').open('rb') as b:
        for i,line in enumerate(f):
            h=int(line.split(" ",1)[0])
            if h not in hosts: continue
            a.seek(56*i);b.seek(72*i)
            ra,rb=a.read(56),b.read(72)
            assert int.from_bytes(ra[:8],'little')==int.from_bytes(rb[:8],'little')==h
            records[h]=(tuple(map(int,line.split()[1:4])),(*struct.unpack_from('<qq',ra,8),*(int.from_bytes(t[j:j+16],'little',signed=True) for t,n in [(ra[24:],2),(rb[8:],4)] for j in range(0,16*n,16))))
    if moved:
        with (here/'rows.bin').open('rb') as f:
            while row:=f.read(56):
                h=int.from_bytes(row[:8],'little')
                if h in records:
                    records[h]=(tuple(int.from_bytes(row[j:j+16],'little',signed=True) for j in (8,24,40)),records[h][1])
    for h in hosts:
        grams=direct(h)[:3]
        terms=direct_terms(h,data,groups)
        print('Full S7',h,grams,terms,flush=True)
        assert records[h]==(grams,terms),records[h]
        wb,ws,z6,y6,z4,y4,z2,y2=terms
        U=R(h.bit_count(),35)+sum(R(a*b,T*(10**6 if moved else 1)) for a,b in zip(grams,sh))+R(wb,105*C)-R(z6+2*z4+2*z2,5040*10**18)
        V=1+R(ws,105*C)-R(y6+2*y4+2*y2,5040*10**18)
        print('Ratio',U/V,flush=True)
        assert V>0
if __name__=='__main__':verify(Path(sys.argv[1]),list(map(int,sys.argv[2:])))
