"""Discovery LP on vertex profiles and contacts to the exceptional zero rows."""
from collections import Counter
from itertools import product
from functools import lru_cache
from math import gcd
import os,sys,ast
os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path.insert(0,'../.solver')
import highspy as hs
import numpy as np

# Root profile mode. The exact proof will need the certificate of the Gram bound.
cost=int(sys.argv[1]) if len(sys.argv)>1 else 19
doubled=int(sys.argv[2]) if len(sys.argv)>2 else 1
edgecap=int(sys.argv[3]) if len(sys.argv)>3 else 21
limit=int(sys.argv[5]) if len(sys.argv)>5 else 14
h12=int(sys.argv[6]) if len(sys.argv)>6 else 0
def pc(z):
    return 45 if not z else 21 if z==1 else 10 if z<12 else 1 if z<23 else 0
def prepare(r,p,z):
    q=r-p
    sizes=[z,p-z,q,45-r,3*r//2]
    rhs=[3*r,p*q,48*r-(p-q)**2,21*z,0,0,9*z*(z-1),(2*r-24)*z,
         -pc(z),0,0,0,0,-3*r//2,0,0,0,0,0]
    # equalities first. Then aggregate >= constraints.
    groups=[set() for _ in sizes]
    upper=1+doubled
    for side,k in enumerate([p,p,q]):
        if not sizes[side]:continue
        n=r-k
        for low in range(0,5,2):
            for high in range(0,limit+1,2):
                s=low+high
                if (side==0)!=(s==0) or s>r:continue
                d=(k-n-s)//2
                for o in range(min(n,edgecap)+1):
                    t=o+d
                    if t<0 or t>=k or not r-24<=t+o<=21:continue
                    # Sum of E weights in the rare neighbourhood plus opposite vertices.
                    f=r//2-6+(low+3*s)//2
                    if doubled:f+=min(o,low//2,1 if low==2 else 0)+min(high//2,n-o)
                    if max(o,5*d-cost)>f:continue
                    if side==2:
                        bottom=max(0,z-o)
                        top=min(n-o,z)
                    else:
                        bottom=max(0,t-(p-z-int(side!=0)))
                        top=min(z-int(side==0),t)
                    for a in range(bottom,top+1):
                        # a red neighbours in Z. The blue ones in Z cannot bear excess.
                        if side<2:
                            ol=o;oh=n-o
                            same=t-a
                        else:
                            ol=o-z+a;oh=n-o-a
                            same=t
                        if ol<0 or oh<0:continue
                        x=min(low,upper*ol);y=min(high,upper*oh)
                        # at most one double incidence in a low neighbourhood
                        if low==4:x=min(x,ol)
                        elif low==2:x=min(x,ol+1)
                        else:x=0
                        # Squared incidence weight at the root and crossing capacity.
                        if high==14:y=min(y,oh+2)
                        if high in (10,12):y=min(y,oh+4)
                        zlow=z-a if side==2 else a
                        zhigh=z-zlow-int(not s)
                        if high==14 and zhigh>11 or high==12 and zhigh>16:continue
                        if low==4 and zlow>17:continue
                        double=(low==2 and doubled and not (z and side==1 and s==2))
                        # The unique degree-12 mark has a much stronger price at low orders.
                        if double and 5*d-7>f:double=False
                        if not double:x=min(x,ol)
                        K0=low+(2 if double else 0)
                        K1=[0,4,10,18,22,20,22,18][high//2]
                        K=min(K0+K1,r-12+s-2*low)
                        if K<s:continue
                        if max(o,5*d-cost)>r//2-6+(low+K)//2+x+y:continue
                        # G >= 0 forces twice the opposite weight <= s+G+x-y
                        total=min(x+y,(18-s+(K+3*low)//2+o)//2)
                        # Opposite excess minus same-sign excess at this root.
                        lower=max(o,5*d-cost)-(r//2-6+(low+K)//2)
                        minG=0
                        if high==14:minG=max(0,13-2*d-2*s,16-k+o-s)
                        if high==12:minG=max(0,h12-2*d-2*s,11-k+o-s)
                        upperdiff=18-2*s+(K+3*low)//2+o-minG
                        base=18-2*s+(K+3*low)//2+o
                        sumhigh=1-d-s
                        if high==14:
                            upperdiff=min(upperdiff,(base+x-11-sumhigh)//2,(base+x-14-2*sumhigh)//2,(base+2*x-11-sumhigh)//3,base-11-sumhigh)
                        if high==12:
                            upperdiff=min(upperdiff,(base+x-4-sumhigh)//2,(base+x-2-2*sumhigh)//2)
                        if lower>upperdiff or lower>x+y or upperdiff < -s:continue
                        total=min(total,(upperdiff+s)//2)
                        if total<0:continue
                        # In high s groups, H=14 needs two doubles and ten singles.
                        # A low or high side has only so many slots outside the zero set.
                        # Matched opposite doubles on the low and high sides.
                        # A unit of red X consumes either a high slot or a low double.
                        # A unit of red X consumes either a low slot or a high double.
                        dl=int(double and ol>0)
                        dh=min(oh,high//2,2 if high==14 else 4)
                        xlow=min(ol,low-int(bool(double and False)))
                        xhigh=min(oh,high)
                        rr=(dl,xlow,xhigh,dh) if side<2 else (xhigh,dh,dl,xlow)
                        if side==2:x,y=y,x
                        groups[side].add((s,o,s*s+2*s,a,
                               (a if side!=2 else 0)-(t if side==0 else 0),
                               (a if side==2 else 0)-(o if side==0 else 0),
                               a*(a-1)-(a if side==0 else 0),
                               s*a+(2*o if side==0 else 0),
                               0,x if side<2 else 0, x if side==2 else 0,
                               y if side<2 else 0,y if side==2 else 0,-s,s,
                               total if side<2 else 0,
                               total if side==2 else 0,upperdiff,-lower,*rr))
    for s in range(0,min(16,r)+1,2):
        d=(p-q-s)//2
        # t and o count red contacts in p and q for a regular root
        for o in range(q+1):
            t=o+d
            if not 0<=t<=p or not r-22<=o+t<=22:continue
            for a in range(max(0,t-p+z),min(t,z)+1):
                if not s and a!=z:continue
                groups[3].add((s,0,s*s,a,0,0,a*(a-1),s*a,-int(not s),0,0,0,0,0,0,0,0,0,0))
    groups[4]=[(0,0,8,0,0,0,0,0,0,-1,-1,0,0,1,-2,-1,-1,-2,2),
               (0,0,8,0,0,0,0,0,0,0,0,-1,-1,1,-2,-1,-1,-2,2),
               (0,0,-8,0,0,0,0,0,0,0,0,0,0,1,-2,0,0,2,-2),(0,)*19]
    groups[3]=[a+(0,)*4 for a in groups[3]]
    groups[4]=[a+((-1,-1,0,0) if j==0 else (0,0,-1,-1) if j==1 else (0,)*4) for j,a in enumerate(groups[4])]
    rhs.extend([0]*4)
    for g,n in zip(groups,sizes):
        if not g and n:return None
    # Every zero-row root u in the negative class has prescribed weighted
    # incidence to the excess neighbours of EACH vertex i. Sum over u in Z.
    for i,group in enumerate(groups):
        fixed=set()
        for row in group:
            s,o,_,a=row[:4]
            target=z*(s//2-int(i>=2))+(a if i==3 else 0)
            if i==4:target=0
            if not 0<=target<=z*s:continue
            diff=tuple(s*max(0,j-a)-max(0,s*j-target) for j in range(1,z+1))
            active=int(s>0 and a==0)
            cap=(min(s,10 if z>=15 or i==2 else 8 if i==3 else 11) if z>=14 else s)*active
            pq=int(i==2 and s==2)
            bound=row[15] if i==1 else row[16]
            # Every opposite edge of a positive two must end at a negative with h=0.
            shift=int(i==4 and row[2]==8)
            x2=(bound if (i==1 and active) or (i==2 and not pq) else 0)-shift
            x2a=(row[9] if i==1 and active else row[10] if i==2 and not pq else 0)-int(i==4 and row[9]==-1)
            x2b=(row[11] if i==1 and active else row[12] if i==2 and not pq else 0)-int(i==4 and row[11]==-1)
            # All E incidences of positive twos must use a recipient h=0.
            x3=(bound if (i==1 and active) or (i==2 and not active) else s if i==2 else cap if i==3 else 0)-shift-2*pq
            fixed.add(row+diff+(-active,cap-2*pq,x2,x2a,x2b,x3))
        groups[i]=fixed
        if sizes[i] and not fixed:return None
    rhs.extend([0]*z+[-(1 if z>=16 else 2 if z>=15 else 4 if z>=14 else 45),0,0,0,0,0])
    return np.array(rhs,dtype=np.int64),np.array(sizes),[np.array(sorted(g),dtype=np.int64) if g else np.zeros((1,len(rhs)),dtype=np.int64) for g in groups]

def works(spec,alpha):
    target,sizes,groups=spec
    return alpha@target>sum(k*(g@alpha).max() for k,g in zip(sizes,groups))
def find(spec):
    target,sizes,groups=spec
    u=hs.Highs();u.setOptionValue('threads',1);u.setOptionValue('output_flag',False)
    n=len(target);b=len(sizes)
    lo=np.array([-1.]*8+[0.]*(n-8)+[-hs.kHighsInf]*b)
    hi=np.array([1.]*n+[hs.kHighsInf]*b)
    u.addCols(n+b,np.r_[-target,sizes],lo,hi,0,[],[],[])
    for k,g in enumerate(groups):
        h=np.zeros((len(g),n+b))
        h[:,:n]=g;h[:,n+k]=-1
        i,j=np.nonzero(h)
        u.addRows(len(g),np.full(len(g),-hs.kHighsInf),np.zeros(len(g)),len(i),np.r_[0,np.cumsum(np.count_nonzero(h,axis=1))],j,h[i,j])
    u.run()
    if u.getModelStatus()!=hs.HighsModelStatus.kOptimal:raise RuntimeError(u.getModelStatus())
    if u.getObjectiveValue()>-1e-7:return None
    x=np.array(u.getSolution().col_value[:n])
    for scale in [1,2,3,4,5,6,10,12,20,24,30,50,100,250,500,1000,10000,1000000,100000000]:
        w=np.rint(x*scale).astype(np.int64)
        if works(spec,w):return w//gcd(*map(int,w))
    raise RuntimeError('rounding')
memo=[]
def check(r,p,z):
    spec=prepare(r,p,z)
    if not spec:return -1
    for i,w in enumerate(memo):
        if len(w)==len(spec[0]) and works(spec,w):return i
    w=find(spec)
    if w is None:return -2
    memo.append(w)
    return len(memo)-1
if __name__=='__main__':
    bad=[];proof=[]
    if len(sys.argv)>4 and sys.argv[4]=='focus':
        cases=ast.literal_eval(open('lf9.log').read().split('open cases ')[1])
    else:cases=[(r,p,z) for r in range(2,45,2) for p in range(1,r+1) for z in range(p+1) if z or p*2>=r]
    for r in range(2,45,2):
        todo=[(p,z) for k,p,z in cases if k==r]
        left=[]
        for p,z in todo:
            a=check(r,p,z);proof.append((r,p,z,a))
            if a==-2:bad.append((r,p,z));left.append((p,z))
        if todo:print(r,len(todo),len(memo),len(left),left[:12],flush=True)
    print('open cases',bad,flush=True)
    with open(f"cap13_{h12}_{cost}_{doubled}_{edgecap}.cert","w") as f:
        for w in memo:print('W',*w,file=f)
        for r in proof:print('P',*r,file=f)
