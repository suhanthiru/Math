"""Independent exact linear checks of the hand lemmas on a three-cycle.

This optional test uses Z3 only. It is not a premise of the main theorem.
All comparisons on proposed allocations are regenerated from physical goods.
"""
from itertools import combinations, product
from z3 import Real, And, Or, Not, SolverFor, unsat

S,A,B,P=range(4)
N=(S,A,B,P)
def all_subsets(x):
    for n in range(len(x)+1):
        yield from combinations(x,n)

def check(q,r):
    z=(0,)
    a=(1,)
    Q=tuple(range(2,2+q))
    X=a+Q
    T=tuple(range(2+q,7))
    V=(7,8)
    f=(9,)
    R=T[:r]
    D=Q+R
    E=Q+T
    full=T+f
    U=(z,X,T,V)
    w=[[Real(f'u{i}_{g}') for g in range(10)] for i in N]
    def val(i,c):return sum(w[i][h] for h in c)
    u=[val(i,U[i]) for i in N]
    s=SolverFor('QF_LRA')
    def verify(label,bad):
        s.push()
        s.add(bad)
        ans=s.check()
        if ans!=unsat:raise ValueError((label,q,r,ans,s.model()))
        s.pop()
    def efx(y):
        if len(set(sum(y,())))!=sum(map(len,y)):raise ValueError('overlap')
        return And(*(val(i,y[i])>=val(i,b[:j]+b[j+1:]) for i in N
                     for b in y for j in range(len(b))))
    s.add(efx(U),*(v>0 for row in w for v in row))
    s.add(val(S,a+f)>u[S],val(A,R+f)>u[A],val(B,z)>u[B],val(A,Q)>val(A,f))
    for i in N:
        s.add(u[i]>=val(i,X),u[i]>=val(i,T),u[i]>val(i,f))
        for k in range(r):
            for L in combinations(T,k):s.add(val(i,L+f)<=u[i])
    # Every f plus r old goods of B is safe by minimum cardinality.
    # Exclude explicitly all resulting path improvements, for B and for S.
    for J in combinations(T,r):
        b=J+f
        s.add(Not(And(efx((z,X,b,V)),val(B,b)>u[B])))
        s.add(Not(And(efx((b,X,z,V)),val(S,b)>u[S])))
    verify('reachable bound',Or(*(val(i,J+f)>u[i] for i in (B,S)
                                 for J in combinations(T,r))))
    if len(T)==r+1:
        # With P,A fixed, can S improve while B fails to improve?
        fail=[]
        for owners in product((S,B,4),repeat=5):
            rest=z+full
            y=list(U)
            for i in (S,B):
                y[i]=tuple(g for g,h in zip(rest,owners) if h==i)
            fail.append(And(efx(y),val(S,y[S])>u[S],val(B,y[B])<=u[B]))
        verify('swap priorities',Or(*fail))
        print('Priority implication checked on all',len(fail),'reassignments')
    # If either S or B is earlier than A, a simultaneous S,B improvement
    # preserving P suffices, regardless of the order of the other two.
    s.add(w[A][7]>w[A][8])  # relabel the pair within the A row
    g=(7,)
    def avoid(y):
        s.add(Not(And(efx(y),val(S,y[S])>u[S],val(B,y[B])>u[B],
                      val(P,y[P])>=u[P])))
    for J in combinations(E,2):
        avoid((a+f,J,z,V))
        avoid((a+f,g,z,J))
    meet=[]
    extra=[]
    for H in all_subsets(D):
        if H==D:continue
        if len(H)>=2:
            avoid((a+f,g,z,H))
            avoid((a+f,z,H,V))
            for h in E:
                if h in H:continue
                avoid((a+f,z+(h,),H,V))
                extra.append(And(val(P,z)<=u[P],val(B,H)>val(B,z),
                                 val(A,z+(h,))>=val(A,g)))
            if (set(H)&set(Q)) and (set(H)&set(R)):
                meet.append(val(B,H)>val(B,z))
    avoid((a+f,D,z,V))
    verify('pair bound',Or(*(val(A,J)>=val(A,g) for J in combinations(E,2))))
    verify('outside pairs',Or(*(val(P,J)>u[P] for J in combinations(E,2))))
    verify('mixed blocker',Not(Or(*meet)))
    verify('favourite',Or(*(w[A][h]>=w[A][7] for h in range(10) if h!=7)))
    verify('singleton top-up',Or(*extra))
    print('Mixed-parcel implications checked',q,r,'premises',s.check(),flush=True)
if __name__=='__main__':
    for q,r in product((1,2),repeat=2):
        check(q,r)
