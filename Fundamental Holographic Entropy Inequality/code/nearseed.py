"""Construct small list-label problems by rounding a fractional hint, then
check only the resulting integer certificate. Exploratory infeasibility
has no mathematical implication about an unrestricted integer map."""
from roundsat import *
from arc import packed,lib,ptr,ct
from pysat.card import CardEnc,EncType
import os

def lists(R,X,Y,cap=3000000):
    Z0=np.floor(Y+1.e-9).astype(np.int16)
    Z1=np.ceil(Y-1.e-9).astype(np.int16)
    N=len(X)
    U=(Z0!=Z1)
    deg=U.sum(1)
    C=(1<<deg).astype(np.int32)
    S=(np.cumsum(C)-C).astype(np.int32)
    n=int(C.sum())
    if n>cap:raise ValueError('candidate space '+str(n))
    P0=packed(R,Z0)
    P=np.repeat(P0,C,axis=0)
    offsets=np.cumsum([0]+[b for m,b in R][:-1])
    idx=np.arange(n,dtype=np.int32)-np.repeat(S,C)
    for h in range(int(deg.max())):
        I=np.flatnonzero(deg>h);J=(np.cumsum(U[I],axis=1)==h+1).argmax(1)
        bit=offsets[J]+Z0[I,J]
        row=np.flatnonzero((idx>>h)&1)
        bit=np.repeat(bit,C[I]//2)
        P[row,bit//64]|=np.uint64(1)<<(bit%64).astype(np.uint64)
    D=np.arange(n,dtype=np.int32)
    return P,S,C,D

def shrink(P,E,S,C,D):
    trace=np.zeros((1,2),np.int32)
    stamp=np.zeros(len(C),dtype=np.int32)
    clen=ct.c_int(0)
    bad=lib.propagate(len(C),len(E),ptr(E),ptr(P),ptr(S),ptr(C),ptr(D),int(C.max()),ptr(trace),ct.byref(clen),len(trace),ptr(stamp))
    return bad,clen.value

def decode(P,R):
    B=np.unpackbits(P.view('u1'),axis=1,bitorder='little')
    X=[];i=0
    for m,b in R:
        X.append(B[:,i:i+b].sum(axis=1))
        i+=b
    return np.column_stack(X)

def sat_lists(R,E,P,S,C,D,limit=20,backend='g4',climits=3000000):
    started=time.monotonic()
    choose=(C[E[:,0]]>1)&(C[E[:,1]]>1)
    F=E[choose]
    if not len(F):return D[S]
    keep=set(F[:,0].tolist()+F[:,1].tolist())
    W={};ids={}
    pos=1
    active=D[S].copy()
    with Solver(name=backend) as solver:
        solver.add_clause([1])
        for i in sorted(keep):
            k=int(C[i])
            idx=D[S[i]:S[i]+k]
            W[i]=[int.from_bytes(x.tobytes(),'little') for x in P[idx]]
            if k==2:
                pos+=1
                ids[i]=[pos,-pos]
            else:
                a=list(range(pos+1,pos+k+1))
                solver.add_clause(a)
                pos+=k
                if k<=6:
                    for j,q in enumerate(a):solver.append_formula([[-q,-h] for h in a[:j]])
                else:
                    enc=CardEnc.atmost(a,1,top_id=pos,encoding=EncType.seqcounter)
                    solver.append_formula(enc.clauses);pos=enc.nv
                ids[i]=a
        for i,j,w in F.tolist():
            if len(W[i])>len(W[j]):i,j=j,i
            L=list(zip(W[j],ids[j]))
            for x,h in zip(W[i],ids[i]):
                ok=[c for z,c in L if (x^z).bit_count()<=w]
                if len(ok)<len(L):solver.add_clause([-h]+ok)
            if solver.nof_clauses()>climits or time.monotonic()-started>limit:return
        print('cnf',len(F),len(keep),pos,solver.nof_clauses(),round(time.monotonic()-started,2),flush=True)
        timer=Timer(limit,solver.interrupt);timer.start()
        try:ok=solver.solve_limited(expect_interrupt=True)
        finally:timer.cancel()
        if not ok:return ok
        model=solver.get_model()
        for i in keep:
            j=next(j for j,c in enumerate(ids[i]) if model[abs(c)-1]==c)
            active[i]=D[S[i]+j]
        return active
def run(row,solve=0,limit=20):
    t=time.monotonic()
    q,X,Y,E=load_row(row)
    n,L,R=terms(q)
    P,S,C,D=lists(R,X,Y,10000000)
    result=shrink(P,E,S,C,D)
    who=result[0]
    print('AC',row,len(X),len(D),int(C.sum()),int(C.max()),int((C==1).sum()),who,round(time.monotonic()-t,2),flush=True)
    if who>=0:return False
    if solve:
        v=sat_lists(R,E,P,S,C,D,limit)
        if v is None or v is False:
            print(row,'unknown/rounding failure',v,flush=True)
            return
        Z=decode(P[v],R)
        save(row,q,X,Z,E)
        print(row,'SAT',round(time.monotonic()-t,2),flush=True)
        return True
if __name__=='__main__':
    for r in get():
        row=r['row']
        if (len(sys.argv)>2 and str(row) not in sys.argv[2:]) or not Path(f'tmp/seedwork_{row}.npz').exists():continue
        if Path(f'certificates/six/{row}.bits.gz').exists():continue
        try:run(row,int(sys.argv[1]))
        except ValueError as e:print(row,repr(e),flush=True)
