from refine import *
from pathlib import Path

auxiliary={
 15:{3:-1,4:486,5:603,6:710},
 16:{3:-1,4:557,5:691,6:812,7:934},
 17:{3:-1,4:634,5:785,6:923,7:1061},
 18:{3:-1,4:696,5:896,6:1049,7:1202,8:1355},
}

def pinpoint(r,k,n,s,limit,q,gamma,W):
    print('Test',k,n,s,limit,q,gamma,W,flush=True)
    for item in feasible(r,k,n,s,limit,q,gamma,W):
        d,v,H,lo,budget=item
        q2=q
        while True:
            surplus=(B(n)-ceil(n*(s-1)+q2*sum(v),2))//(r-1)-T(n,r)
            q3=max(q2,r if n==k*r and surplus<k-1 else 0,ceil((3*k-2)*n-2*k*(k-1)*r-2*(T(n,r)+surplus),k) if k>=4 else 1)
            if q3==q2:break
            q2=q3
        if q2*sum(v)>2*limit-n*(s-1):continue
        u=test(r,k,n,s,limit,q2,gamma,W,*item)
        if u is not None:
            print('survivor',item,u,flush=True)
            return u
    return None

raw=Path(__file__).resolve().parent.joinpath('check15.py').read_text()
raw=raw[raw.index('def verify'):raw.index('        # Intermediate claims')]
raw=raw.replace('        exclude(k,k*r+1','        print("core",r,k,flush=True)\n        exclude(k,k*r+1').replace('result=feasible','result=pinpoint')
raw+="""
        value=auxiliary[r].get(k,0)
        if value:
            if value<0:
                exclude(k,k*r,cap(k,k*r))
                N[k]-=1
            else:
                exclude(k,k*r,value-1)
                certified[k,k*r]=value
    return tests
"""
exec(raw)
if __name__=='__main__':
    r=int(sys.argv[1])
    if len(sys.argv)>2:
        auxiliary[r].update(dict(zip(range(4,r),map(int,sys.argv[2:]))))
    print(verify(r))
