"""Exact verifier for folded boxes with mixed steps, independent of the search.
No dependencies outside the Python standard library and verify.py.
Binary table rows are in increasing mixed-radix order, left block zero fastest.
An output is one little-endian integer, with the first right block in low bits.
"""
from verify import require,unpack
import math,sys,json,gzip,itertools
from pathlib import Path

def geometry(v,steps,groups,k=1):
    n,L,R=unpack(v,k)
    require(len(steps)==len(groups)==len(L),'dimensions')
    radix=[];stepdelta=[];back=[];size=1
    for i,(X,a) in enumerate(L):
        require(type(steps[i])==int and steps[i]>0 and a%steps[i]==0,'step')
        radix.append(size);stepdelta.append(size*steps[i]);size*=a+1
        back.append([(j,Y,b) for j,(Y,b) in enumerate(L) if j>i and groups[i]==groups[j]])
    def words():
        mass=[0]*len(L)
        def enum(i,key):
            if i<0:
                yield key,mass
                return
            mass[i]=0
            yield from enum(i-1,key)
            X,a=L[i]
            for j,Y,b in back[i]:
                if (mass[j] and X.isdisjoint(Y)) or (X<Y and mass[j]!=b):return
            for z in range(steps[i],a+1,steps[i]):
                mass[i]=z
                yield from enum(i-1,key+z*radix[i])
        yield from enum(len(L)-1,0)
    pins={}
    for i in range(n+1):
        key=sum(radix[j]*a for j,(S,a) in enumerate(L) if i in S)
        y=0;t=0
        for S,b in R:
            if i in S:y|=((1<<b)-1)<<t
            t+=b
        require(pins.setdefault(key,y)==y,'incompatible pins')
    return words,pins,t,radix,stepdelta

def data(v,path,steps,groups,k=1):
    with gzip.open(path,'rb') as source:
        meta=json.loads(source.readline())
        raw=source.read()
    require(meta==dict(vector=v,k=k,steps=steps,groups=groups,format='bits-le'),'box metadata')
    words,pins,bits,radix,delta=geometry(v,steps,groups,k)
    B=(bits+7)//8
    require(len(raw)%B==0,'row width')
    T={};edges=0;pos=0;prev=-1
    for key,x in words():
        require(key>prev and pos<len(raw),'order or missing row')
        prev=key
        z=int.from_bytes(raw[pos:pos+B],'little');pos+=B
        require(z<1<<bits,'bad high bits')
        for i,a in enumerate(x):
            if a:
                h=T.get(key-delta[i])
                if h is not None:
                    require((z^h).bit_count()<=steps[i],'bad edge')
                    edges+=1
        T[key]=z
    require(pos==len(raw) and all(T[x]==z for x,z in pins.items()),'pin or table length')
    return T,dict(points=len(T),edges=edges,outputs=len(set(T.values())),bits=bits)

def double_check(v,T):
    """Explicitly evaluate both rounded copies on every compatible unit word.
    Concatenating the two outputs does not require sorting again.
    """
    n,L,R=unpack(v)
    words,pins,bits,radix,delta=geometry(v,[1]*len(L),[0]*len(L))
    even=[(j,r) for j,(r,(_,a)) in enumerate(zip(radix,L)) if a%2==0]
    V={};edges=0
    for key,x in words():
        gap=sum(r for j,r in even if x[j]%2)
        u=T[key-gap];w=T[key+gap]
        z=u|(w<<bits)
        for j,a in enumerate(x):
            if a:
                p=V.get(key-radix[j])
                if p is not None:
                    require((z^p).bit_count()<=2,'scaled edge')
                    edges+=1
        V[key]=z
    require(all(V[x]==y|(y<<bits) for x,y in pins.items()),'doubled pins')
    return dict(points=len(V),edges=edges,outputs=len(set(V.values())),bits=2*bits)

def choice(v,name):
    n,L,R=unpack(v)
    if name=='half':
        return [math.gcd(a,2) for M,a in L],[0]*len(L)
    if name=='halfeq':
        s=[math.gcd(a,2) for M,a in L]
        return s,s
    if name=='equal':
        s=[a for M,a in L];return s,s
    if name=='unit':
        s=[1]*len(L);return s,s
    if name=='real':return [a for M,a in L],[0]*len(L)
    if name.startswith('split_'):
        from interval_check import project
        project(v)
        _,m,p,q=name.split('_')
        ms=[i for i,(M,a) in enumerate(L) if 0 in M and len(M)==3]
        stars=[i for i,(M,a) in enumerate(L) if 0 in M and len(M)==4]
        s=[1]*len(L);s[ms[int(m)]]=2
        for j,i in enumerate(stars):
            if j not in (int(p),int(q)):s[i]=2
        return s,s
    raise ValueError(name)

def check(v,name,path=None,expand=True,k=1):
    if not path:path=f'certificates/F7_{name}.bits.gz'
    s,g=choice(v,name)
    if k!=1:
        require(name=='real','scaled domain')
        s=[k*a for a in s]
    T,stats=data(v,path,s,g,k)
    print(name,stats,flush=True)
    if name=='half' and expand:print('doubled unit box',double_check(v,T),flush=True)
    return stats

if __name__=='__main__':
    from encode import vector
    v=vector(7,Path('records/F7.txt').read_text().strip())
    for name in sys.argv[1:] or ['half']:check(v,name)
