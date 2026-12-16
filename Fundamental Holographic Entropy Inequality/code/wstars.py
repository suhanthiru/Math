"""Search all compatible center patterns for weighted stars of old tight profiles."""
from wswitch import simplify
from wrank import *
from wstrong import get
from fastmed import pt
from fractions import Fraction
from scipy.optimize import linprog
import ctypes as ct
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options')
libstar=ct.CDLL(str(Path('tmp/wstars.dll').resolve()))

def packed(A):
    h=(-A.shape[1])%64
    return np.ascontiguousarray(np.packbits(np.pad(A,((0,0),(0,h))),axis=1,bitorder='little')).view(np.uint64)
def words(X,Y,alpha,beta):
    def block(V,W):
        F=np.empty((len(V),sum(W)),np.uint8);r=0
        for j,k in enumerate(W):
            F[:,r:r+k]=(V[:,j,None]>np.arange(k))
            r+=k
        return packed(F)
    return np.column_stack([block(X,alpha),block(Y,beta)])
def profiles(q):
    rc,(m,P,T)=fast(q.tolist());assert rc
    F=[]
    for i,t in enumerate(T):F.append(i if t is None else tuple(F[j] for j in t))
    X=np.array([evaltree(8,f)[0] for f in F])
    return X,F
def screen(p):
    A=Path('tmp/cstar_'+p.name+'.npz')
    q=p.q;I=np.flatnonzero(q>0);J=np.flatnonzero(q<0);K=np.r_[I,J]
    H,T=profiles(q)
    assert len(K)<64
    if A.exists():
        O=np.load(A)
        return O['out'],O['tie'],H,T,K,O['ids'],O['ptr'],O['rows']
    M=H[:,K]
    k=np.load(f'tmp/grid_lift_{p.name}.npz')
    X,Y=k['X'],k['Z']
    out=np.column_stack([X>0,Y>0]).astype(np.uint8)
    alpha=q[I].tolist();beta=(-q[J]*2).tolist()
    tie=np.column_stack([np.zeros_like(X),((Y>0)&(Y<-2*q[J]))]).astype(np.uint8)
    x=words(X//2,Y,alpha,beta);r=words(H[:,I]*q[I],H[:,J]*(-2*q[J]),alpha,beta)
    assert x.shape==(len(X),3) and r.shape==(len(T),3)
    print('packed',x.shape,r.shape,len(K),p.time(),flush=True)
    bits=packed(out);frac=packed(tie);masks0=packed(M)
    count=np.zeros(len(X),np.int32);ids=np.zeros(len(X),np.int32);ptr=np.zeros(len(X)+1,np.int32)
    rows=np.empty(35000000,np.int32)
    u=libstar.screen(len(X),len(T),pt(x),pt(r),pt(masks0),pt(bits),pt(frac),ct.c_uint64((1<<len(K))-1),
        pt(count),pt(ids),pt(ptr),pt(rows),len(rows))
    assert u>=0,u
    ids=ids[:u];ptr=ptr[:u+1];rows=rows[:ptr[-1]]
    print('neighbors',count.sum(),count.max(),'eligible',len(ids),len(rows),p.time(),flush=True)
    np.savez(A,out=out,tie=tie,ids=ids,ptr=ptr,rows=rows)
    return out,tie,H,T,K,ids,ptr,rows

def margins(C):
    n=len(C);cap=np.ones(n,bool)
    good=(~C)
    for _ in range(11):
        G=good[cap].astype(np.int16)
        if len(G)<4 or G.sum(0).min()<2:return
        j,k=np.nonzero(np.tril(G.T@G==0,-1))
        if not len(j):return cap
        keep=cap&((good[:,j]|good[:,k]).all(1))
        if keep.sum()==cap.sum():return cap
        cap=keep
    return cap
def generate(H,C,d,X,q):
    f=d[X]
    y=(C[:,:len(X)]@f).astype(float)
    extra=np.flatnonzero((q==0)&(d!=0))
    U=H[:,extra]
    # If the neighbors already force a majority sign, the coordinate is linear.
    P=C.astype(np.int16);a=P.sum(0)
    nz=[]
    for i in extra:
        F=H[:,i].astype(np.int16)
        if np.any(F@P==F.sum()):y+=d[i]*F
        elif np.any((1-F)@P==(1-F).sum()):y+=d[i]*(1-F)
        else:nz.append(i)
    if not nz and not y.any():return
    pos=[i for i in nz if d[i]>0];neg=[i for i in nz if d[i]<0]
    # Ignore identical columns and any constraints on the empty set.
    L=np.unique(C,axis=1);h=len(H);m=len(pos)
    A=np.zeros((L.shape[1]+2*m,h+m))
    b=np.zeros(len(A));b[:L.shape[1]]=0.5;A[:L.shape[1],:h]=L.T
    for j,i in enumerate(pos):
        A[-1-2*j,:h]=-H[:,i]
        A[-2-2*j,:h]=H[:,i]-1
        A[-1-2*j,h+j]=1
        A[-2-2*j,h+j]=1
    one=np.r_[np.ones(h),np.zeros(m)]
    for choices in it.product([0,1],repeat=len(neg)):
        c=np.r_[y,d[pos]]
        for s,i in zip(choices,neg):c[:h]+=d[i]*abs(H[:,i]-s)
        if not np.any(c>0):continue
        r=linprog(-c,A,b,one[None,:],[1],method='highs-ds',options=dict(threads=1,time_limit=2))
        if r.status==2:return
        if r.status or r.fun>=-1e-8:continue
        v=[Fraction(float(x)).limit_denominator(10000) for x in r.x[:h]]
        k=math.lcm(*(a.denominator for a in v))
        if k>10000000:continue
        return [int(a*k) for a in v]
def run(limit=430):
    p=get('V7p_star0:2','wstar',['wj','sw','wd','wf','wx','wl','wvar','wc'])
    if not len(p.N):return p.finish()
    out,tie,H,T,K,ids,ptr,rows=screen(p)
    ordered=np.argsort(np.diff(ptr))
    hx=H[:,K];solved=0;tested=0
    active=np.array([up(d) for d in ll(p.N)])
    print('start',len(ids),len(rows),p.time(),flush=True)
    for h in ordered:
        k=ids[h];R=rows[ptr[h]:ptr[h+1]]
        C=(hx[R]!=out[k]);C=np.column_stack([C,~C[:,tie[k]!=0]])
        ok=margins(C);tested+=1
        if ok is None:continue
        R=R[ok];C=C[ok];solved+=1
        if solved%100==1:print('centers',tested,solved,'neighbors',len(R),'time',p.time(),flush=True)
        for g in active:
            if (np.array(p.R)@g).any():continue
            for d in (g,-g):
                w=generate(H[R],C,d,K,p.q)
                if not w:continue
                G=simplify([(a,T[i]) for a,i in zip(w,R) if a],None,8)
                if p.include(G):p.show()
                break
        if p.time()>limit or not len(p.N):break
    print('checked',tested,solved,p.time(),flush=True)
    p.show();p.finish()
if __name__=='__main__':run(*map(int,sys.argv[1:]))
