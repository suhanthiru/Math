"""Explore triangulations over the six-terminal graph lattice."""
from fivecone import *
f=dict(np.load('tmp/hec5.npz'))
M=f['M'];B=f['B'];R=f['R']
def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x-=y
def packed(x):return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
sets=[packed(x==0) for x in M]
root=(1<<len(B))-1
known={}
stat=Counter()
def facets(Z,dim,faces):
    local={x&Z for x in faces}
    local.discard(Z)
    out=[]
    for z in sorted((x for x in local if x.bit_count()>=dim-1),key=lambda u:(-u.bit_count(),u)):
        if z.bit_count()==dim-1 and not any(z&~y==0 for y in out):out.append(z)
        elif z.bit_count()>dim-1 and not any(z&~y==0 for y in out):out.append(z)
    return out
def apex(Z,faces,method=0):
    if method==1:return (Z&-Z).bit_length()-1
    a=[0]*len(B)
    for y in faces:
        w=1<<(y.bit_count() if method==0 else int(math.log(y.bit_count())*8))
        for i in bits(y):a[i]+=w
    return max(bits(Z),key=a.__getitem__)
def count(Z,dim,fs,method=0):
    if Z.bit_count()==dim:return 1
    if Z in known:return known[Z]
    stat[dim]+=1
    F=facets(Z,dim,fs)
    assert len(F)>=dim
    i=apex(Z,F,method)
    t=sum(count(x,dim-1,F,method) for x in F if not (x>>i&1))
    known[Z]=t
    return t
def report(method,types):
    start=time.monotonic();num=0
    for k in types:
        i=int(np.flatnonzero(R==k)[0])
        c=count(sets[i],15,sets,method)
        num+=c
        print(k,'rays',sets[i].bit_count(),'t',c,'total',num,'faces',len(known),'time',round(time.monotonic()-start,2),flush=True)
    print('counts',dict(stat),flush=True)
if __name__=='__main__':report(int(sys.argv[1]),list(map(int,sys.argv[2:])) or [16,17,18,5,7,8,14,15,4,11,6,3,12,13,10,2,1,9])
