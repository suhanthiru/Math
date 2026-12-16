"""Rigorous fixed-N witness check, using only size-four support.
Normalize the raw weights to sum binomial(N,4) mathematically, never in float.
"""
from exact import *
from singletons import check as check_singletons
from edge import matrices,pivots,good,paircut
from collections import defaultdict
import hashlib

def paired_groups(s):
    pairs=list(it.combinations(range(4),2))
    return np.array([(*a,*b,2,2) for a,b in it.combinations_with_replacement(pairs,2)
            if len(set(a+b))==s],dtype=np.int32)
def cones(X,w,N,d1,d2,threads):
    demand(N>=4 and type(N) is int,'number of points')
    check_singletons(d1)
    T=Table(d1,d2,pair_only=True)
    check_mul(T.lib)
    T.groups=[None]+[paired_groups(s) for s in (2,3,4)]
    demand([len(v) for v in T.groups[1:]]==[6,12,3],'group lengths')
    xs=[np.zeros((1,0)),np.zeros((0,1)),np.zeros((0,3)),X]
    P,L,mass=pack(xs,np.r_[0.,w])
    demand(0<mass<1<<18,'mass')
    print('PASS domains, N',N,'unnormalized quadruple mass',mass,'sites',len(w),'entries',T.nc)
    P=P[112:]
    # Multiply the induced moment by (N-2)(N-3) and divide by
    # binomial(N,4)/mass. All remaining coefficients are integers.
    coeffs={2:2,3:N-2,4:(N-2)*(N-3)}
    nc=T.nc;cols=[0]*nc
    timer=time.monotonic()
    with ThreadPoolExecutor(threads) as pool:
        batch=max(48,math.ceil(len(w)/(threads*6)))
        for k,co in coeffs.items():
            jobs=[pool.submit(T.chunk,k,P[112*a:112*(a+batch)]) for a in range(0,len(w),batch)]
            for j,f in enumerate(jobs):
                block=f.result()
                for i in range(nc):cols[i]+=block[i]*co
                if j+1==len(jobs) or (j+1)%(2*threads)==0:
                    print('union size',k,j+1,'/',len(jobs),'elapsed',round(time.monotonic()-timer,1),flush=True)
    factor=2*sum(co*len(T.groups[k-1]) for k,co in coeffs.items())
    T.test(cols,len(w),mass,orientations=factor)

def moment(X,w,N,d=18):
    vals=defaultdict(int)
    E=list(it.combinations(range(4),2))
    rest=[[l for l in range(4) if l!=i and l!=j] for i,j in E]
    G=[[ONE]*4 for j in range(4)]
    for row,z in zip(X,w):
        u=tofixed(z,1<<(B-SHIFT))
        for (i,j),a in zip(E,row):G[i][j]=G[j][i]=tofixed(a,ONE)
        for (i,j),(p,q) in zip(E,rest):
            r=G[i][p]-G[j][p];s=G[i][q]-G[j][q]
            vals[G[i][j]]+=u*(r*r+s*s+2*(N-3)*r*s)
    J=[0]*(d+1)
    for t,b in vals.items():
        for i in range(d+1):J[i]+=b;b*=t
    mass=sum(tofixed(z,1<<(B-SHIFT)) for z in w)
    return [Q(a*math.comb(N,4),mass*(N-3)*ONE**(j+2)) for j,a in enumerate(J)]
def main():
    src=sys.argv[1];d1,d2,h,threads=map(int,sys.argv[2:6])
    data=np.load(src,allow_pickle=False)
    X=data['x4'];w=data['w'];N=int(data['N'])
    print('file sha256',hashlib.sha256(Path(src).read_bytes()).hexdigest())
    demand(X.dtype==np.float64 and w.dtype==np.float64 and len(X)==len(w) and w.ndim==1,'input')
    J=moment(X,w,N,max(h,7))
    print('B0',float(paircut(J)),'B1',float(paircut(J,(0,2,8,7))))
    print('localizer pivots',[[float(q) for q in pivots(A)] for A in matrices(J,h)])
    demand(good(J,h),'edge cone')
    cones(X,w,N,d1,d2,threads)
    print('PASS prescribed size',N,'kernel',d1,d2,'arbitrary marginal functions and edge weights through degree',h)
if __name__=='__main__':main()
