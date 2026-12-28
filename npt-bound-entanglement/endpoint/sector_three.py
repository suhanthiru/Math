"""Exact combination of the signed input and two four-qutrit sector certificates."""
from sector_extension import *
def solve(A,y):
    n=len(y)
    assert len(A)==n and all(len(r)==n for r in A)
    M=[list(map(Q,r))+[Q(w)] for r,w in zip(A,y)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        M[i],M[j]=M[j],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for h,r in enumerate(M):
            if h!=i:M[h]=[x-r[i]*z for x,z in zip(r,M[i])]
    return [r[-1] for r in M]
def data(kappa=Q(0)):
    a,b,u=rows()
    d=powers(Q(1,2));d[2]+=Q(1,2)
    d=[x-kappa*y for x,y in zip(d,[2,-1,2,2,2])]
    H=[a,b,d,[Q(1)]*5]
    z=solve([r[:4] for r in H],[0,0,0,1])+[Q(0)]
    assert min(z)>=0 and sum(z)==1
    for r in H[:3]:assert sum(x*y for x,y in zip(r,z))==0
    return H,z
def values(t,H,z):
    c=powers(t)
    A,B,C,g=solve(list(zip(*H))[:4],c[:4])
    dt=[x-A*a-B*b-C*d-g for x,a,b,d in zip(c,*H[:3])]
    assert dt[:4]==[0]*4 and min(A,B,C,dt[4])>0
    assert g==sum(x*y for x,y in zip(c,z))
    return A,B,C,g,dt[4],B/16+C/32
def limit(z,N):
    def f(t):return sum(x*y for x,y in zip(z,powers(t)))
    i,j=4979*N//10000,N//2
    while i+1<j:
        m=(i+j)//2
        if f(Q(m,N))>0:i=m
        else:j=m
    return Q(i,N)
def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    H,z=data()
    t0=limit(z,10**12)
    assert t0==Q(497912482973,10**12)
    print('saturation profile',[float(x) for x in z])
    for t in [t0,t0+Q(1,10**12),Q(1,2)]:
        r=values(t,H,z)
        print('t',t,'multipliers then g, d4, pD coefficient',[float(v) for v in r])
        g,d,k=r[3:]
        if t==t0:
            assert g>Q(5,10**13) and k>Q(3085,10**9) and d>Q(361,10**7)
        elif t<Q(1,2):assert g<0
        else:
            assert g>Q(-4115118,10**9)
            assert d>Q(6874,10**6) and k>Q(58,10**5)
            assert -g/2<Q(2057559,10**9)
    H,z=data(Q(1,75000))
    t0=limit(z,10**12)
    assert t0==Q(497912482978,10**12)
    print('with 1/75000 comparison, saturation profile',[float(x) for x in z])
    for t in [t0,t0+Q(1,10**12),Q(1,2)]:
        r=values(t,H,z)
        print('t',t,'multipliers then g, d4, pD coefficient',[float(v) for v in r])
        g,d,k=r[3:]
        if t==t0:
            assert g>Q(13,10**13) and k>Q(3086,10**9) and d>Q(361,10**7)
        elif t<Q(1,2):assert g<0
        else:
            assert g>Q(-4115116,10**9)
            assert d>Q(6874,10**6) and k>Q(58,10**5)
            assert -g/2<Q(2057558,10**9)
    print('THREE CERTIFICATE COMBINATION PASS')
if __name__=='__main__':main()
