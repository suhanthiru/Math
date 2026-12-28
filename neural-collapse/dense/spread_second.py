"""Independent interval proof by changing five input variables to five preactivations.
All 62 nonempty proper labelled supports are used. No permutation quotient or constants from spread_cert.
"""
from flint import arb as R,arb_mat as M,ctx
from itertools import combinations,product
from pathlib import Path
import csv,sys
ctx.prec=208
def mat(n,m,f):return M([[f(i,j) for j in range(m)] for i in range(n)])
def diag(a):return mat(len(a),len(a),lambda i,j:a[i] if i==j else 0)
def crop(A,x,y,z,t):return M([[A[i,j] for j in range(z,t)] for i in range(x,y)])
def check(A,edge):
    # Symmetric LDL pivots in the original order, with an explicit strict slack.
    x=A.tolist();n=len(x)
    for i in range(n):
        b=x[i][i]
        assert b>edge
        for j in range(i+1,n):
            t=x[j][i]/b
            for l in range(i+1,j+1):
                x[j][l]-=t*x[l][i]
def mixed(X,Rm):
    T=(X.transpose()*Rm).tolist()
    return mat(8,8,lambda i,j:T[i][j-5] if i<5<=j else (T[j][i-5] if j<5<=i else 0))
def run(mu,ratio,PD,PS,price,floor,rho):
    a=R(mu)/10;eta=R('0.12')*(1-a);l=R(ratio)/100*(R(2)/3).sqrt()/6
    b=eta*(1+a)/(2*(1-a)*(1-a));k=b/(1-2*l*b)
    P=diag([R(PS)]*2+[R(PD)]*3+[R(1)]*3)
    q=R(3).sqrt()
    vec=[[2,0],[-1,q],[-1,-q]]
    X=M([vec[i//2]+[4*int(i//2==j)*(-1)**i for j in range(3)] for i in range(6)])/(2*R(5).sqrt())
    Dt=mat(3,6,lambda i,j:(-1)**j*int(j//2==i))
    Ct=mat(3,6,lambda i,j:R(int(j//2==i))-R(1)/3)
    offset=R(price)*(Dt.transpose()*Dt-R(floor)*Ct.transpose()*Ct)
    edge=R('1e-6')
    cases=[]
    for n in range(1,6):
        ncases=nmask=0
        for I in combinations(range(6),n):
            nmask+=1
            J=[j for j in range(6) if j not in I]
            # First n coordinates are active preactivations, the rest free.
            perm=list(I)+J
            Y=M([X.tolist()[i] for i in perm[:5]]).inv().tolist()
            B=mat(8,8,lambda i,j: Y[i][j] if i<5 and j<5 else int(i==j and i>=5))
            H=mat(6,8,lambda i,j:int(j<n and i==I[j]))
            shift=H.transpose()*offset*H
            def block(k,subset):
                y=[0,0,0]
                for j in subset:y[j]=R(-1)/(6*len(subset))
                y[k]+=R(1)/6
                return y
            zero=[0,0,0]
            ref=mixed(X,M([block(i//2,[0,1,2]) if i in I else zero for i in range(6)]))
            F=R(rho)*ref/2-l*(1+k*l)*P
            tables=[]
            for i in I:
                y=i//2
                tables.append([block(y,o) for o in [[y],[y,(y+1)%3],[y,(y+2)%3],[y,(y+1)%3,(y+2)%3]]])
            for v in product(*tables):
                ncases+=1
                m=M([v[I.index(i)] if i in I else zero for i in range(6)])
                T=mixed(X,m)
                A=P*T
                score=(A+A.transpose()-R(rho)*T)/2+k*T*A+F
                full=shift-B.transpose()*score*B
                U=crop(full,n,8,n,8)
                L=crop(full,0,n,n,8)
                check(U,edge)
                Z=crop(full,0,n,0,n)-L*U.inv()*L.transpose()
                # An interval crossing zero can be replaced by its negative absolute bound.
                W=mat(n,n,lambda i,j:Z[i,j] if i==j else (R(0) if Z[i,j]>0 else -Z[i,j].abs_upper()))
                check(W,edge)
        cases.append(dict(mu=mu,ratio=ratio,size=n,masks=nmask,vertices=ncases,floor=floor,min_pivot_exceeds='1e-6'))
    print(mu,ratio,sum(v['vertices'] for v in cases),'passed',flush=True)
    return cases
def save(rows,tag):
    with (Path(__file__).resolve().parent/'logs'/('spread_second'+tag+'.csv')).open('w',encoding='ascii',newline='') as f:
        d=csv.DictWriter(f,fieldnames=list(rows[0]));d.writeheader();d.writerows(rows)
if __name__=='__main__':
    assert __debug__
    settings=[(0,98,'1.076','1.123','.03746','1.24','.888'),
              (0,93,'.948','1.037','.03271','.56','1.028'),
              (9,98,'.998','.6545','.05691','.42','1.201'),
              (9,93,'1.27','.715','.126','.03','.955')]
    if len(sys.argv)==1:save([v for t in settings for v in run(*t)],'')
    elif sys.argv[1]=='--combine':
        rows=[]
        for i in range(4):
            file=Path(__file__).resolve().parent/'logs'/f'spread_second_{i}.csv'
            rows+=list(csv.DictReader(file.open(encoding='ascii')))
        assert len(rows)==20 and sum(int(v['vertices']) for v in rows)==46112
        save(rows,'')
    else:save(run(*settings[int(sys.argv[1])]),'_'+sys.argv[1])
