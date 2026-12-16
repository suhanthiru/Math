"""Round from near-solution with bit constraints, lazily adding failed edges.
A search heuristic. A successful integer table is independently validated."""
from nearseed import *
from itertools import combinations
def run(row=2,backend='mc',limit=600,seed='tmp/focused2.npy',accelerate=1):
    q,X,Y,E=load_row(row)
    n,L,R=terms(q)
    init=time.monotonic()
    with np.load(f'tmp/seedlist_{row}.npz') as f:P,S,C,E=f['P'],f['S'],f['C'],f['E']
    P0=np.bitwise_and.reduceat(P,S,axis=0)
    P1=np.bitwise_or.reduceat(P,S,axis=0)
    Z0=decode(P0,R).astype(np.int16)
    Z1=decode(P1,R).astype(np.int16)
    assert (Z0<=Z1).all() and (Z1-Z0).max()==1
    mask=Z1>Z0
    Z=decode(P[np.load(seed)],R).astype(np.int16)
    assert ((Z0<=Z)&(Z<=Z1)).all()
    print('start',backend,'vars',int(mask.sum()),'width',Z.shape[1],'sec',time.monotonic()-init,flush=True)
    active=np.zeros(len(E),bool)
    cur=np.zeros_like(Z0,dtype=np.int32);N=0
    base=Z0.tolist();var=mask.tolist();last={}
    ix={};atoms={};prefs={}
    neu=[];seq=[]
    def new():
        nonlocal N
        N+=1;return N
    first=Z.copy()
    def bit(i,j):
        if not var[i][j]:return 0
        key=(i,j)
        if key not in ix:
            p=new()
            cur[i,j]=p;ix[key]=p
            prefs[p]=p if first[i,j]>Z0[i,j] else -p
            neu.append(prefs[p])
            seq.append(key)
        return ix[key]
    def edge(i,j,d):
        a,b=base[i],base[j]
        D=[]
        for h in range(len(R)):
            p,r=bit(i,h),bit(j,h)
            if a[h]!=b[h]:
                d-=abs(a[h]-b[h])
                if a[h]<b[h]:p,r=r,p
                if p:D.append(p)
                if r:D.append(-r);d+=1
            elif p and r:
                w=new()
                sat.add_clause([-p,r,w]);sat.add_clause([p,-r,w])
                D.append(w);neu.append(-w)
            elif p or r:D.append(p or r)
        if d<0:raise RuntimeError('empty box')
        if d>=len(D):return
        D=[-x for x in D]
        if d==0:
            for x in D:sat.add_clause([x])
        elif backend=='mc':sat.add_atmost([-x for x in D],d)
        elif d==1 and len(D)<8 or len(D)<5:sat.append_formula(list(combinations(D,d+1)))
        else:
            nonlocal N
            c=CardEnc.atmost([-x for x in D],d,top_id=N,encoding=EncType.seqcounter)
            N=c.nv;sat.append_formula(c.clauses)
    A,B,D=E.T
    flags=np.zeros(len(Z),np.uint8)
    s=time.monotonic()
    with Solver(name=backend) as sat:
        prev=None
        for turn in range(3000):
            if prev is None:
                bad=np.flatnonzero(loss(E,Z)>0)
            else:
                changed=np.any(Z!=prev,1)
                h=np.flatnonzero((changed[A]|changed[B])&~active)
                bad=h[loss(E[h],Z)>0]
            if not len(bad):
                print('pass',row,turn,N,int(active.sum()),round(time.monotonic()-s,3),flush=True)
                save(row,q,X,Z,E)
                return True
            assert not active[bad].any()
            add=bad
            speed=accelerate
            if speed and (turn<6 or turn%4==0):
                flags[:]=0
                flags[A[bad]]=1;flags[B[bad]]=1
                if speed==2:
                    D2=np.flatnonzero((flags[A]|flags[B])&(~active))
                    flags[A[D2]]=1;flags[B[D2]]=1
                add=np.flatnonzero((flags[A]|flags[B])&(~active))
            active[add]=1;neu.clear()
            for i,j,d in E[add].tolist():edge(i,j,d)
            if neu:sat.set_phases(neu)
            if turn<10 or turn%10==0:print('cycle',turn,'bad',len(bad),'with',int(active.sum()),'vars',N,'clauses',sat.nof_clauses(),'s',round(time.monotonic()-s,2),flush=True)
            if time.monotonic()-s>limit:break
            sat.conf_budget(150000)
            ok=sat.solve_limited()
            if ok is not True:
                print('restricted solver',ok,turn,flush=True)
                return ok
            model=np.array([0]+sat.get_model(),dtype=np.int32)
            prev=Z;Z=prev.copy()
            key=cur>0;Z[key]=Z0[key]+(model[cur[key]]>0)
    return None
if __name__=='__main__':run(backend=sys.argv[1] if len(sys.argv)>1 else 'mc',accelerate=int(sys.argv[2]) if len(sys.argv)>2 else 1)
