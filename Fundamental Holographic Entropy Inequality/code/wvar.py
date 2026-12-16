from wrepair import *
from itertools import product
from labels import size
def exactly(X,w,a):
    A=np.flatnonzero((a<0)&(w.q==0))
    # Enumerate the possible cuts of each outside negative term in d.
    B=np.r_[w.left,A]
    C=w.ms[B]
    first=[];second=[]
    for i,j in combinations(range(len(B)),2):
        m,n=map(int,[C[i],C[j]])
        if m&n==m:first.append((i,j))
        if m&n==n:first.append((j,i))
        if m&n==0:second.append((i,j))
    base=X[9:].copy()
    R=[X[:9]]
    for v in product([0,1],repeat=len(A)):
        base[:,A]=v;Y=base[:,B]
        ok=np.ones(len(Y),bool)
        for i,j in first:ok&=(Y[:,i]<=Y[:,j])
        for i,j in second:ok&=((Y[:,i]&Y[:,j])==0)
        R.append(base[ok])
    return np.vstack(R)
def expand(w,g,d,T=0,cap=60):
    A,S=w.labels(g)
    p=w.p
    # Try both extreme minimum cuts, and the neighboring legal input words.
    Z=w.sample(A,0)
    maps=[Z]
    if T>=1:
        for i in w.left:
            sel=(A[:,i]==0)
            Y=Z[sel].copy()
            if len(Y):
                Y[:,i]=1
                maps.append(Y)
    if T>=2:
        H=Z[9:].copy()
        for i in w.left:
            y=H.copy();y[:,i]^=1;maps.append(y)
    R=np.vstack(maps)
    if ((w.q==0)&(d<0)).sum()<=4:
        R=exactly(R,w,d)
    K=np.flatnonzero((w.q>0)|((w.q==0)&(d<0)))
    ids=np.unique(R[:,K],axis=0,return_index=True)[1];ids.sort()
    R=R[ids]
    if len(R)>cap:
        R=R[np.r_[np.arange(9),9+w.seed.choice(len(R)-9,cap-9,replace=False)]]
    return R
def main(key='wvar',timeout=420):
    p=get('V7p_star0:2',key,['wj','sw','wd','wf','wl','wx','sign'])
    if not len(p.N):p.finish();return
    w=Repair(p)
    obj={}
    for f in sorted(Path('tmp').glob('graph_h*_negative.json')):
        h=json.loads(f.read_text())
        if len(h['entropy'])!=255:continue
        obj[f.stem]=(h['graph'],np.array(h['entropy']))
    for i in [0,1,2,2,2,2]:
        D=np.array([t*d for d in w.D for t in [1,-1]])
        order=[]
        for d in D:
            m=((d<0)&(w.q==0)).sum()
            for name,(g,s) in obj.items():
                if (s@d==0) and not (i and 'corner' in name):continue
                order.append(((s@d<=0,m,s@w.q/(abs(s@d)+.2)),name,g,d))
        for _,name,g,d in sorted(order,key=lambda x:x[0]):
            if not len(p.N) or p.time()>timeout:break
            if (np.array(p.R)@d).any():continue
            T=expand(w,g,d,i,cap=58 if i<2 else 72)
            print('try',name,'expand',i,len(T),'sec',p.time(),flush=True)
            w.tryit(T,d,limit=4,edges=None if len(T)<60 else 6,tag=name)
    p.show();p.finish()
if __name__=='__main__':main()
