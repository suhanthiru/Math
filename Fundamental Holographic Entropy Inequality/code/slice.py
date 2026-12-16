"""Investigate the geodesic subdomains of F7 (search only)."""
import numpy as np
from listsearch import *
from encode import vector,terms,dist,pins
from labels import costs
import itertools

def support_solver(Y,S,C,D,E,L,R,keep,solver='cadical195',cf=30000,out=None):
    t=time.monotonic()
    indices,=np.nonzero(keep&(C>1))
    check=keep&(C>1)
    E=E[check[E[:,0]]&check[E[:,1]]]
    Z=[]
    for y in Y.tolist():
        z=0
        for p,(_,v) in zip(y,R):z=z<<v|((1<<p)-1)
        Z.append(z)
    with Solver(name=solver) as sat:
        k=0
        A={}
        nc=0
        for i in indices.tolist():
            l=int(C[i]);s=int(S[i])
            if l==2:
                k+=1;V=[k,-k]
            else:
                V=list(range(k+1,k+l+1));k+=l
                sat.add_clause(V);nc+=1
                if l<6:
                    for j,b in enumerate(V):
                        for c in V[:j]:sat.add_clause([-b,-c]);nc+=1
                else:
                    enc=CardEnc.atmost(lits=V,bound=1,encoding=EncType.seqcounter,top_id=k)
                    k=enc.nv
                    sat.append_formula(enc.clauses);nc+=len(enc.clauses)
            A[i]=[(Z[y],v) for y,v in zip(D[s:s+l].tolist(),V)]
        for j in range(0,len(E),100000):
            for x,y,d in E[j:j+100000].tolist():
                left,right=A[x],A[y]
                if len(left)>len(right):left,right=right,left
                for p,a in left:
                    nb=[b for q,b in right if (p^q).bit_count()<=d]
                    if len(nb)!=len(right):sat.add_clause([-a]+nb);nc+=1
        sat.conf_budget(cf)
        p=int(keep.sum())
        build=round(time.monotonic()-t,2)
        ok=sat.solve_limited()
        print('slice',p,'nontrivial',len(A),'e',len(E),'vars',k,'clauses',nc,'build',build,'status',ok,
              't',round(time.monotonic()-t,2),sat.accum_stats()['conflicts'],flush=True)
        if ok and out:
            model=sat.get_model()
            V=np.full(len(S),-1,np.int32)
            for i,lst in A.items():
                a=next(j for j,(_,b) in enumerate(lst) if model[abs(b)-1]==b)
                V[i]=D[S[i]+a]
            np.save(out,V)
        return ok

def main():
    row='F7'
    n,L,R=terms(getvec(row,'unit'))
    with np.load('tmp/par_F7_unit.npz') as g:
        X,Y,S,C,D,E=[g[k] for k in ('X','Y','S','C','D','E')]
    d=costs(n,L,X)
    P=pins(n,L)
    gap=np.full(len(X),1000,dtype=np.int32)
    sizes=set()
    for a,b in itertools.combinations(range(n+1),2):
        g=(d[:,a]+d[:,b]-dist(P[a],P[b]))//2
        np.minimum(gap,g,out=gap)
        p=int((g==0).sum())
        if p in sizes:continue
        sizes.add(p)
        print('pair',a,b,flush=True)
        if support_solver(Y,S,C,D,E,L,R,g==0) is False:break
    for t in (2,3,4,5,8,1000):
        keep=(C<=t) if t==2 else ((C<=t)&(gap==0))
        ok=support_solver(Y,S,C,D,E,L,R,keep,cf=80000,out=f'tmp/F7slice{t}')
        if ok is False:break

if __name__=='__main__':main()
