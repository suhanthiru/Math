"""Search additional Hip examples. Only a positive table has mathematical force."""
from gridsolve import *
from verify import require
from boxcheck import check,data

def spec(tag):
    target=dict(V7='V7',V7p="V7'",P7='P7',P7split='P7',Y7='Y7',X7='X7',halfVP="(V7'+P7)/2",Q8='Q8',Q8p="Q8'",Q8pp="Q8''",Q8A="Q8A")
    w,_,kind=tag.partition('_')
    if tag in ('V7half','V7phalf'):
        v=hipvec(target[tag[:-4]])
        n,L,R=terms(v)
        return v,1,n,L,R,[math.gcd(2,a) for m,a in L],[0]*len(L)
    v=hipvec(target.get(w,w))
    k=1 if w in ('V7','V7p','P7','P7split','Y7') else 2
    n,L,R=terms(v,k)
    step=[a for m,a in L]
    if w=='P7split':step[next(i for i,(m,a) in enumerate(L) if m==102)]=1
    group=step if kind!='real' else [0]*len(L)
    return v,k,n,L,R,step,group

def save(tag,raw=None):
    v,k,n,L,R,step,group=spec(tag)
    if raw is None:
        with np.load(f'tmp/grid_{tag}.npz') as f:
            assert f['q'].tolist()==v and f['steps'].tolist()==step and f['groups'].tolist()==group
            raw=f['Z']
    assert raw.min()>=0 and np.all(raw<=np.array([b for _,b in R]))
    width=sum(b for _,b in R)
    B=(width+7)//8
    P=np.zeros((len(raw),B*8),np.uint8)
    t=0
    for i,(m,b) in enumerate(R):
        P[:,t:t+b]=(raw[:,i,None]>np.arange(b))
        t+=b
    info=dict(vector=v,k=k,steps=step,groups=group,format='bits-le')
    path=Path(f'certificates/{tag}.bits.gz')
    path.write_bytes(gzip.compress(json.dumps(info,separators=(',',':')).encode()+b'\n'+np.packbits(P,axis=1,bitorder='little').tobytes(),mtime=0))
    del P
    a,b=data(v,path,step,group,k)
    print('checked',tag,b,flush=True)

def run(tag,seed=0):
    v,k,n,L,R,step,group=spec(tag)
    if Path(f'tmp/grid_{tag}.npz').exists():return save(tag)
    if test(v,step,group,tag,scale=k,seed=seed,cap=24,rounds=2,dur=22):
        save(tag)
if __name__=='__main__':
    for tag in sys.argv[1:]:
        try:run(tag)
        except Exception as e:print('failed',tag,repr(e),flush=True)
