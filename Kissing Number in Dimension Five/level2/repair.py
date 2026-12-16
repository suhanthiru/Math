"""Search for and certify convex mixtures repairing full univariate edge localizers."""
from edge import *
from mix import real
from functools import lru_cache
from collections import Counter
from itertools import chain
import time

def two_poles(t,d):
    # x,y with inner product t and 6 additional points a(x-y)/|x-y|+sqrt(1-a^2)*w.
    # w ranges over a 3-D cross polytope orthogonal to x,y; a^2=1/(2(1-t)).
    if not -1<=t<=0:raise ValueError(t)
    b=1/(2*(1-t))
    return 8,[36*t**j+6*(4+t-6*b)**2*Q(1,2)**j+6*(t-2-6*b)**2*Q(-1,2)**j for j in range(d+1)]
def pyramid(t,k,d):
    # One apex and k equidistant points. Base has common inner product 1/2.
    if not (2*k*t*t<=k+1 and 2*t<=1 and k<=4):raise ValueError((t,k))
    return k+1,[k*(k-1)**2*(t-Q(1,2))**2*t**j for j in range(d+1)]
def points(name):
    return np.asarray(json.loads((BASE.parent/'controls'/(name+'.json')).read_text())['rows'],np.int64)

@lru_cache(None)
def candidate(tag,d=18):
    if tag[0]=='P':return two_poles(Q(tag[1],tag[2]),d)
    if tag[0]=='T':return pyramid(Q(tag[1],tag[2]),tag[3],d)
    return real(tag[0],tag[1:],d)
def list_codes():
    tags=[]
    for name in ['D5','L5','Q5','R5']:
        X=points(name)
        for y in [*np.eye(5,dtype=int),X[0],X[5],X[-1],X[-4],X[19],np.ones(5,dtype=int)]:
            order=np.argsort(X@y,kind='stable')
            for k in [2,4,5,6,8,10,12]:
                tags.append((name,*sorted(map(int,order[:k]))))
    tags.extend(('P',-j,100) for j in range(0,101))
    tags.extend(('T',j,100,4) for j in range(-79,50))
    seen=set()
    for v in tags:
        n,m=candidate(v)
        key=(n,*m[:9])
        if key not in seen and m[0]>0:
            seen.add(key)
            yield v

def cheb(d):
    # Integer multiples of Chebyshev polynomials on [-1,.5], exact.
    p=[[Q(1)]+[Q(0)]*d,[Q(1,3),Q(4,3)]+[Q(0)]*(d-1)]
    for j in range(2,d+1):
        p.append([Q(2,3)*v+Q(8,3)*w-z for v,w,z in zip(p[-1],[0]+p[-1],p[-2])])
    return p[:d+1]
def converted(m,d):
    T=cheb(d)
    return np.array([float(sum(x*y for x,y in zip(r,m))) for r in T])
def symforms(d):
    # Return a map sending Chebyshev moments to the entries of the localizers.
    factors=([.75,.75],[1.5,-1.5]) if d%2 else ([1.],[.5625,0.,-.5625])
    for h in factors:
        n=(d+1-len(h))//2+1
        B=np.zeros((n,n,d+1))
        for i,j in itertools.product(range(n),repeat=2):
            for z in [i+j,abs(i-j)]:
                for k,t in enumerate(h):
                    B[i,j,z+k]+=t/4
                    B[i,j,abs(z-k)]+=t/4
        yield B
def solve_mix(m,N,tags,d,verbose=False):
    import cvxpy as cp
    v0=converted(m,d)
    # all other rows are genuine codes with N_i < N, variables y_i share lost objective
    pool=[candidate(tag) for tag in tags]
    pop=np.array([v[0] for v in pool],float)
    V=np.array([converted(v[1],d) for v in pool])
    diff=(V-v0)/(float(N)-pop)[:,None]
    y=cp.Variable(len(tags),nonneg=True)
    moment=v0+diff.T@y
    cons=[y@(1./(float(N)-pop))<=1.]
    for B in symforms(d):
        n=len(B)
        M=cp.reshape(B.reshape(n*n,d+1)@moment,(n,n),order='C')
        cons.append(M >> 2.e-7*np.eye(n))
    pr=cp.Problem(cp.Minimize(cp.sum(y)),cons)
    try:
        pr.solve(solver='CLARABEL',max_iter=250,verbose=verbose)
    except cp.error.SolverError:
        print('degree',d,'CLARABEL failed. Trying SCS as a heuristic.')
        pr.solve(solver='SCS',eps=1.e-6,max_iters=2500,verbose=verbose)
    if pr.value is None or not np.isfinite(pr.value):
        print('degree',d,'no candidate',pr.status)
        return
    print('degree',d,pr.status,'estimate',float(N)-pr.value,flush=True)
    if y.value is None:return
    coeff=y.value/(float(N)-pop)
    which=np.flatnonzero(coeff>1.e-7)
    for idx in sorted(which,key=lambda i:-coeff[i])[:5]:print(tags[idx],round(float(coeff[idx]),9))
    if pr.value>float(N)-42.9:return
    for factor in [1,1.0001,1.001,1.01]:
        values=[(Q(round(coeff[i]*factor*10**9),10**9),tags[i]) for i in which]
        test=verify(m,N,values,d,silent=True)
        if test:
            print('exact >',float(test),'using',len(values),'codes',flush=True)
            return test,values

def verify(m,N,values,d,silent=False):
    s=sum(x for x,t in values)
    if s>1 or any(v<0 for v,t in values):raise ArithmeticError('mixture')
    v=[(1-s)*a for a in m[:d+1]]
    n=(1-s)*N
    for x,t in values:
        q,y=candidate(t)
        v=[u+x*a for u,a in zip(v,y)]
        n+=x*q
    if not good(v,d):return False
    if not silent:
        print('N',n,float(n))
        print('pivots',[[float(x) for x in pivots(A)] for A in matrices(v,d)])
    return n

if __name__=='__main__':
    xs,w=read(sys.argv[1]);N=Q.from_float(float(w[0]))
    m=moment(xs,w,18)
    show(sys.argv[1],m)
    tags=list(list_codes())
    print('candidates',len(tags),flush=True)
    for d in map(int,sys.argv[3:] or range(7,19)):
        ans=solve_mix(m,N,tags,d)
        if ans:
            q,values=ans
            dest=BASE/'scratch'/f'{sys.argv[2]}-mix{d}.json'
            dest.write_text(json.dumps(dict(n=str(q),values=[(str(x),t) for x,t in values])),encoding='ascii')
