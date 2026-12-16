"""Enumerate unknown extra terminals on U6. All screens exploratory."""
from fastmed import *
from stars import *
from lift import fmt
from labels import size
from starfibre import tight_rank
libp=ct.CDLL(str(Path('tmp/pinextend.dll' if os.name=='nt' else 'tmp/pinextend.so').resolve()))
def input_data(v,d=-1):
    n,L,R=terms(v)
    assert L==[(m,1) for m,k in L]
    assert [k for m,k in R]==[4]*6+[1]*6+[3]
    X,Y=signed(v)
    X=np.ascontiguousarray(X@(1<<np.arange(len(L),dtype=np.int32)),dtype=np.int32)
    Y=Y.astype(np.int32)
    deg=np.array([codes(x) for x in pins(n,L)[:6]]+[codes(x[6:12]) for x in pins(n,R)[:6]],np.int32)
    S=[]
    for p0,p1,t in it.product(it.permutations(range(3)),it.permutations(range(3,6)),range(2)):
        p=(p1+p0) if t else (p0+p1)
        if d!=-1 and p[d]!=d:continue
        S.append([L.index((sum(1<<p[i] for i in range(n) if m>>i&1),1)) for m,a in L])
    S=S*(72//len(S))
    Z=np.array([sum(1<<i for i,(m,a) in enumerate(L) if m.bit_count()==5)],np.uint32)
    B=np.array([[0]*6+[1]*6+[6]],np.int32)
    return X,Y,Z,B,deg,np.asarray(S,np.int32)
def enumerate_lifts(v,slack=0):
    s=time.monotonic()
    d=0 if slack>0 else -1
    X,Y,Z,B,deg,S=input_data(v,d)
    st=np.zeros(8,np.int64)
    R=np.empty((3500000,14),np.int32)
    n=libp.u6(pt(st),len(X),pt(X),pt(Y),len(Z),pt(Z),pt(B),pt(deg),pt(S),len(R),pt(R),d,slack)
    print('raw',n,st.tolist(),round(time.monotonic()-s,3),flush=True)
    assert n>=0
    R=R[:n].copy()
    A=((R[:,0,None]>>np.arange(23,dtype=np.int32))&1).astype(np.int16)
    return np.column_stack([A,R[:,1:].astype(np.int16)])
def stats(v,X,tag):
    t=time.monotonic()
    n,L,R=terms(v)
    keep=[]
    for k,row in enumerate(X.tolist()):
        q=lv(v,row[:23],row[23:])
        r=fast(q,3500)
        if r[0] is not False:
            keep.append((row,q,r[1][0]))
    print('median',len(keep),'sec',round(time.monotonic()-t,3),flush=True)
    K=[k for k,z in enumerate(keep) if z[-1]!=42 or sum(z[0])>0]
    if not K:return
    Q=np.array([z[1] for z in keep],np.int16)
    W,H=starset(n+1,3,16)
    remain=[]
    for j in range(0,len(Q),250):
        h=Q[j:j+250]
        use=(H@h.T).min(0)>=0
        remain.extend(keep[j+i] for i in np.flatnonzero(use))
    print('star',len(remain),'sec',round(time.monotonic()-t,3),flush=True)
    np.save(f'tmp/pin_{tag}.npy',np.array([z[0] for z in remain],np.int16))
    out={}
    for k,(x,q,m) in enumerate(remain):
        if any(a==tuple(x[:23]) for a in pins(n,L)):continue
        rc=fast(q,7000)
        if rc[0]:
            r=tight_rank(q,rc)
            if k<18:print(k,r,fmt(q),flush=True)
            out[k]=r
            if r[-1]<=2:print('possible',k,r,flush=True)
    if out:print('top',sorted(out.items(),key=lambda z:(z[1][-1],-z[1][-2]))[:10],flush=True)
if __name__=='__main__':
    for s in sys.argv[1:] or ['0']:
        v=hipvec('U6')
        X=enumerate_lifts(v,int(s))
        np.save(f'tmp/rawpin_u6_{s}.npy',X)
        stats(v,X,'u6_'+s)
