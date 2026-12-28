"""Exact rational moving-trajectory bounds for the six-example Gram. No solvers or random inputs."""
from flint import fmpq as Q, fmpq_mat as M
from math import isqrt
from itertools import product
from fractions import Fraction as F
import csv,sys
from pathlib import Path
out=Path(__file__).resolve().parent/'logs'
# mu as an integer percentage, penalty as percentage of Lambda, p_difference, p_mean, price, target, radial multiplier
cases=[(0,98,'1.076','1.123','.03746','1.24','.888'),
       (0,93,'.948','1.037','.03271','.56','1.028'),
       (90,98,'.998','.6545','.05691','.42','1.201'),
       (90,93,'1.27','.715','.126','.03','.955')]
def q(x):return Q(str(F(str(x))))
def arr(n,m,fun):return M([[fun(i,j) for j in range(m)] for i in range(n)])
def eye(n):return arr(n,n,lambda i,j:int(i==j))
def sub(A,I):return M([[A[i,j] for j in I] for i in I])
def top(A,n):return sub(A,range(n))
def lim(x):return float(int(x.numerator)/int(x.denominator))
def pivots(A):
    last=Q(1);d=[]
    for i in range(1,A.nrows()+1):
        det=top(A,i).det()
        assert det>0,(A,i)
        d.append(det/last);last=det
    return min(d)
def constants(mu,r):
    assert mu in (0,90) and r in (98,93)
    # Lambda^2 = 1/54. Round ell outward by integer square roots.
    step=Q(12,100) if mu==0 else Q(12,1000)
    a=Q(mu,100)
    b=step*(1+a)/(2*(1-a)**2)
    unit=10**14
    h=isqrt((unit*r)**2//540000)
    lo=Q(h,unit);hi=Q(h+1,unit)
    assert lo**2<Q(r*r,540000)<hi**2 and 2*b*hi<1
    return b/(1-2*b*hi),lo*(1+b*lo/(1-2*b*lo))
def vertex(i,j,t):
    k=i//2
    if t==0:return Q(0)
    if t==1:return Q(3*int(k==j)-1,18)
    return Q(int(k==j)-int((k+t-1)%3==j),12)
def certificate(case):
    mu,r,*args=case
    pd,ps,p,c,z=map(q,args)
    k,a=constants(mu,r)
    assert min(pd,ps,p,c,z)>0
    rows=[]
    for reps in product(range(3),repeat=3):
        if tuple(sorted(reps,reverse=True))!=reps or sum(reps) in (0,6):continue
        I=[i for i in range(6) if i%2<reps[i//2]]
        n=len(I)
        # Gram parts X P_diff X' and X P_mean X'.
        d=arr(n,n,lambda i,j:int(I[i]//2==I[j]//2)*(-1)**(I[i]+I[j]))
        v=arr(n,n,lambda i,j:Q(3*int(I[i]//2==I[j]//2)-1,3))
        gd=Q(4,5)*d;gs=Q(3,10)*v
        g=gd+gs
        assert g==arr(n,n,lambda i,j:Q(10 if i==j else (-6 if I[i]//2==I[j]//2 else -1),10))
        gp=pd*gd+ps*gs;gn=(gd/pd+gs/ps).inv()
        loss=k*gp+(gp-g*gn*g)/(4*a)
        r0=arr(n,3,lambda i,j:vertex(I[i],j,1))
        Fb=eye(n)+gn*g
        S=a*gn+p*(d-c*v)
        lo1=lo2=Q(1000);worst1=worst2=''
        count=0
        for tup in product(range(4),repeat=n):
            R=arr(n,3,lambda i,j:vertex(I[i],j,tup[i]))
            B=a*eye(3)-R.transpose()*loss*R
            J=Fb*R+z*(r0-R)
            T=S-k*R*R.transpose()-J*B.inv()*J.transpose()/4
            assert T==T.transpose() and B==B.transpose()
            # Remove positive off-diagonal coefficients for nonnegative h.
            Z=arr(n,n,lambda i,j:T[i,j] if i==j else min(T[i,j],Q(0)))
            b1=pivots(B)
            b2=pivots(Z)
            if b1<lo1:lo1=b1;worst1=''.join(map(str,tup))
            if b2<lo2:lo2=b2;worst2=''.join(map(str,tup))
            count+=1
        rows.append(dict(momentum=mu,r=r,pd=str(pd),ps=str(ps),price=str(p),floor=str(c),radial=str(z),
               representative=''.join(map(str,reps)),vertices=count,min_B=lim(lo1),min_T=lim(lo2),smallest_B=worst1,smallest_T=worst2))
    assert sum(z['vertices'] for z in rows)==1700
    print(mu,r,c,' minimum pivots',min(z['min_B'] for z in rows),min(z['min_T'] for z in rows),flush=True)
    return rows
def save(name,rows):
    with (out/(name+'.csv')).open('w',encoding='ascii',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
if __name__=='__main__':
    assert __debug__
    save('spread_cert',[z for c in cases for z in certificate(c)])
