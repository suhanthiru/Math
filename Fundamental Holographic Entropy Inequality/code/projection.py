"""Fast LP screen. Each demanded obligation comes from a forced median
projected onto one geodesic interval, together with its ambient slack.
Only exact witnesses from a separate computation are used for final claims."""
from fastmed import fast,terms,pins,lv,hipvec,samples,enc,dec
from stars import *
from labels import size,vertices,output_labels
from lift import fmt
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import warnings
warnings.filterwarnings("ignore",message='Unrecognized options')

def profile(v):
    n,L,R=terms(v)
    rc,z=fast(v)
    if rc is not True:return
    small=max(sum(a for _,a in S) for S in (L,R))<=64
    if small:
        X=[dec(x,L) for x,y in z[1]];Y=[dec(y,R) for x,y in z[1]]
    else:
        def unpack(s,A):return [(s>>j&1)*a for j,(_,a) in enumerate(A)]
        X=[unpack(x,L) for x,y in z[1]];Y=[unpack(y,R) for x,y in z[1]]
    return n,L,R,np.asarray(X,np.int32),np.asarray(Y,np.int32),z[2]

def condition(v,p=None,q=0,P=None):
    if P is None:P=profile(v)
    if P is None:return
    n,L,R,F,G,_=P
    if p is None:p=n
    x=F^F[p];y=G^G[p]
    def sub(side,M,u):
        rev=(1<<(n+1))-1
        I=sorted([j for j,t in enumerate(M[q]) if t],key=lambda j:
                 (side[j][0]^(rev if u[j] else 0)).bit_count())
        E=[(side[j][0]^(rev if u[j] else 0),side[j][1]) for j in I]
        return E,M[:,I],I
    ll,A,U=sub(L,x,F[p])
    rr,B,W=sub(R,y,G[p])
    slack=x.sum(1)-y.sum(1)
    if slack.min()<0 or slack[q]!=0:return
    # x_t clipped onto the interval of inputs. The required output there
    # must get at least this overlap with the projected image of t.
    low=2*A.sum(1)-slack
    needs={}
    for h in np.flatnonzero(low>0):
        a=tuple(A[h].tolist())
        b=tuple(np.flatnonzero(B[h]).tolist())
        if len(b)==len(rr):continue
        d=int(low[h])
        if (a,b) not in needs or d>needs[a,b][0]:needs[a,b]=d,int(h)
    return ll,rr,needs,(U,W)

def points(ll):
    # Determine the actual feasible interval by order, even if p,q
    # are artificial. In that case there may also be disjointness.
    return list(vertices(ll,'real'))

def solve(L,R,needs,X=None,limit=10,farkas=False):
    if X is None:X=points(L)
    k=len(R);m=len(X);idx={x:i for i,x in enumerate(X)}
    c=[];u=[];b=[];E=[]
    for (x,t),(d,h) in needs.items():
        if x not in idx:return False,[],None
        i=idx[x]
        c.extend(i*k+a for a in t)
        u.extend([len(b)]*len(t))
        b.append(-0.5*d)
    for i,x in enumerate(X):
        for h,a in enumerate(x):
            if a:
                j=idx.get(x[:h]+(0,)+x[h+1:])
                if j is not None:E.append((i,j))
    h=len(b)
    s=np.arange(k,dtype=np.int32)
    w=np.arange(k*len(E),dtype=np.int32)+h
    J=np.asarray(E,np.int32).reshape(-1,2)*k
    I=np.concatenate([u,w,w]).astype(np.int32)
    V=np.concatenate([c,(J[:,0,None]+s).ravel(),(J[:,1,None]+s).ravel()]).astype(np.int32)
    a=np.ones(len(I));a[:len(c)+len(w)]=-1
    C=coo_matrix((a,(I,V)),shape=(h+len(w),m*k)).tocsr()
    D=coo_matrix((np.ones(k*m),(np.arange(k*m,dtype=np.int32)//k,np.arange(k*m,dtype=np.int32))),shape=(m,m*k)).tocsr()
    b=np.concatenate([b,np.zeros(len(w))])
    masses=np.array(X,dtype=np.int32).sum(1)
    bounds=[(0,t) for _,t in R]*m
    if farkas:
        from scipy.sparse import hstack
        col=np.zeros(len(b));col[:h]=-1
        o=linprog(np.r_[np.zeros(m*k),1],hstack([C,col[:,None]]),b,
                 hstack([D,np.zeros((m,1))]),masses,bounds=bounds+[(0,None)],
                 method='highs-ds',options={'threads':1,'time_limit':limit})
        return o,E,X
    o=linprog(np.zeros(m*k),C,b,D,masses,bounds=bounds,method='highs',options={'threads':1,'time_limit':limit})
    return True if o.status==0 else False if o.status==2 else None,E,o.x

def cases(mode):
    if mode=='lives':
        for name,c in samples():
            yield name,lv(hipvec('F7'),c[:20],c[20:])
    elif mode.startswith('tf'):
        for j,line in enumerate(Path(f'tmp/{mode}.jsonl').read_text().splitlines()):
            w=json.loads(line)
            if w['k']%2:yield 'tf'+str(j),w['q']
    elif mode.endswith('.jsonl'):
        for j,line in enumerate(Path(mode).read_text().splitlines()):
            w=json.loads(line)
            yield Path(mode).stem+str(j),w['q']
    else:yield mode,hipvec(mode)

def scan(name,v,cap=40000,limit=6):
    t=time.monotonic();P=profile(v)
    if P is None:print('no closure',name,flush=True);return
    n,L,R,F,G,_=P
    tests=[]
    for i in range(n+1):
        for j in range(i):
            a=condition(v,i,j,P)
            if not a:continue
            l,r,c,axes=a
            tests.append((size(l,False)*len(r),i,j,l,r,c))
    ok=0
    print('screen',name,'forced',len(F),'tests',len(tests),'sec',round(time.monotonic()-t,2),flush=True)
    for cost,p,q,l,r,c in sorted(tests,key=lambda x:x[0]):
        if cost>cap or not cost:continue
        res,E,x=solve(l,r,c,limit=limit)
        if res is False:
            print('NEG',name,p,q,cost,len(c),'sec',round(time.monotonic()-t,2),flush=True)
            Path(f'tmp/project_reject_{name}.json').write_text(json.dumps(dict(q=v,p=p,r=q)))
            return False
        if res:ok+=1
    print('pass',name,ok,'sec',round(time.monotonic()-t,2),flush=True)
    return True
if __name__=='__main__':
    for arg in sys.argv[2:]:
        for tag,v in cases(arg):
            scan(tag,v,int(sys.argv[1]))
