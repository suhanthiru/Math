"""Search a set of certificates covering all choices of the forbidden
partition at each child. A biased output rules out at most two choices.
"""
from transfers import *
from scipy.sparse import hstack,vstack,eye,csc_matrix

def flexpairs(E,p,max_empty=2,maxconn=2):
    inc=incident(E)
    full=(1<<len(E))-1
    out=[]
    for f in space(E,p):
        S=tuple(state(f,star) for star in inc)
        if (S[:p]+S[p+1:]).count(3)>max_empty: continue
        a=connectors(E,p,f)
        b=connectors(E,p,f^full)
        if a and b and len(a[0])+len(b[0])<=maxconn: out.append((f,S,a,b))
    return out

def flex_matrix(E,p,max_empty=2,maxconn=2):
    n=len(E)//2
    F=flexpairs(E,p,max_empty,maxconn)
    A=[];B=[];C=[]
    # alternative to the full product. For two non-unique completion families,
    # split their choices and enforce equality between the two sums of weights.
    tags=[]; cost=[]; extra=0
    def add(f,S,a,b,coef=0):
        idx=len(tags); tags.append((f,a,b))
        cost.append(len(a)+len(b))
        ids=[4*i+x for i,x in enumerate(S)]+[4*n+i for i in a+b]
        if coef: ids+=[6*n+extra]
        A.extend(ids);B.extend([idx]*len(ids));C.extend([1]*(len(ids)-(coef!=0)))
        if coef:C.append(coef)
    for f,S,L,R in F:
        if len(L)*len(R)<=len(L)+len(R):
            for a,b in product(L,R): add(f,S,a,b)
        else:
            for a in L: add(f,S,a,(),1)
            for b in R: add(f,(),(),b,-1)
            extra+=1
    M=coo_matrix((np.array(C,float),(A,B)),shape=(6*n+extra,len(tags))).tocsc()
    return tags,M,cost

def setup(E,p,M,cost,tmax):
    n=len(E)//2
    Y=np.zeros((n*4,3*n))
    for v in range(n):
        for j in range(3):
            # Sum q_vj equals the 0/4 probability at v. q_vj = bias
            # selecting the heavy class j in the output distribution.
            Y[4*v:4*v+4,3*v+j]=[-1 if j==i or i==3 else 1 for i in range(4)]
    a=hstack([M[:4*n],csc_matrix(Y)])
    b=hstack([M[4*n:6*n],csc_matrix((2*n,3*n))])
    if M.shape[0]>6*n: a=vstack((a,hstack([M[6*n:],csc_matrix((M.shape[0]-6*n,n*3))])))
    if tmax!=Q(1,3):
        b=vstack((b,hstack((csc_matrix((n,M.shape[1])),csc_matrix(np.kron(np.eye(n),np.ones((1,3))))))))
    return a.tocsc(), b.tocsc(), np.array([1/6]*(2*n)+([float(tmax)]*n if tmax!=Q(1,3) else []))

def flex(E,p,pkg,h,t,ban,tmax=Q(1,6),prior=None):
    n=len(E)//2
    tags,M,cost,A,B,b=pkg
    # ban is a list of bitmasks of forbidden biases
    allowed=[(0,0 if v==p or ban[v]>>i&1 else None) for v in range(n) for i in range(3)]
    rhs=sum([target(h,t) if v==p else target(0,0) for v in range(n)],[])+[0]*(A.shape[0]-4*n)
    cc=[1. if prior==None else prior[i] for i in range(3*n)]
    r=linprog([a*1e-6 for a in cost]+cc,A_eq=A,b_eq=np.array(rhs,dtype=float),
              A_ub=B,b_ub=b,bounds=[(0,None)]*len(tags)+allowed,method='highs-ds',
              options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not r.success:
        if r.status!=2: raise RuntimeError(r.message)
        return None
    active=[[i for i in range(3) if x>1e-8] for xrow in np.split(r.x[-3*n:],n) for i0 in [0] for x in [xrow[0]]] if False else [[i for i,x in enumerate(row) if x>1e-8] for row in np.split(r.x[-3*n:],n)]
    return active, r, rhs

def package(E,p,tmax,limits=(2,2)):
    tags,M,cost=flex_matrix(E,p,*limits)
    return (tags,M,cost,*setup(E,p,M,cost,tmax))

def solve_covers(E,p,h,t,tmax=Q(1,6),pkg=None,limits=(2,2),maxsol=150):
    n=len(E)//2
    if pkg is None: pkg=package(E,p,tmax,limits)
    # A box covers the Cartesian product of permitted child partitions.
    # Use a simple recursive splitting procedure to find any uncovered point.
    left=[7]*n; left[p]=1
    def uncovered(L,valid):
        if not valid: return L
        B=valid[0]
        for j in range(n):
            if L[j]&~B[j]:
                u=L.copy(); u[j]&=~B[j]
                found=uncovered(u,[b for b in valid[1:] if u[j]&b[j]])
                if found:return found
                L[j]&=B[j]
                if not L[j]:return
    sol=[]; boxes=[]
    while True:
        L=uncovered(left.copy(),boxes)
        if not L: return sol,None
        if len(sol)>=maxsol: return sol,'limit'
        ban=[mask&-mask for mask in L]
        val=flex(E,p,pkg,h,t,ban,tmax)
        if not val:return sol,ban
        active,r,rhs=val
        box=[7^sum(1<<j for j in indices) for indices in active]
        sol.append((box,r,rhs))
        boxes.append(box)
        boxes.sort(key=lambda b:sum(x.bit_count() for x in b),reverse=True)

if __name__=='__main__':
    tmax=Q(sys.argv[1])
    for n in map(int,sys.argv[2:]):
        ok=bad=0
        t=time.perf_counter()
        hist=defaultdict(int)
        for j,E in enumerate(orders(n)):
            for p in pivots(E):
                pkg=package(E,p,tmax)
                for h,alpha in [(0,0)]+[(i,tmax) for i in range(3)]:
                    sol,err=solve_covers(E,p,h,alpha,tmax,pkg)
                    if err:
                        if bad<12: print('fail',n,j,p,h,str(alpha),len(sol),err,flush=True)
                        bad+=1
                    else:
                        ok+=1;hist[len(sol)]+=1
        print('n',n,'ok',ok,'bad',bad,'hist',dict(hist),'sec',round(time.perf_counter()-t,2))
