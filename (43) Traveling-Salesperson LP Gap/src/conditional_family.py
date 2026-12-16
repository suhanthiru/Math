"""Find polynomial coefficients attaining the sharp obstruction at every length >=6."""
from conditional import inside,candidates,weights,O,outer
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F

def main():
    cols=[]
    for i,T in candidates(False):
        k,a,b,c,d,*U=T
        m=a+b+c+d
        slope=m+sum(v or 2 for v in U)
        c0=m+2*k-2*U.count(0)
        need=2+(i==1)
        assert slope>=6 and c0+6*(slope-6)>=need
        if slope!=6 or c0!=need:continue
        cols.append([*[int(i==s) for s in range(3)],*T[:5],*[v or 2 for v in U],*[int(v==0) for v in U]])
    print('eligible',len(cols))
    M=np.array(cols,int).T
    # t=h-6. Seek a nonnegative polynomial multiplier P(t) and
    # nonnegative polynomial weights W_r(t) clearing every equation.
    for degree in range(1,7):
        size=len(cols)*(degree+1)+degree
        I=np.eye(size,dtype=int)
        P=I[-degree:]
        F=np.array([M@I[i:i+len(cols)] for i in range(0,size-degree,len(cols))])
        Z=np.zeros(size,int)
        def mul(poly,co):
            return np.array([sum((x*poly[i-j] for j,x in enumerate(co) if 0<=i-j<len(poly)),Z)
                             for i in range(len(poly)+len(co)-1)])
        D=mul(P,[172,26]);N=mul(P,[172,27])
        A=[P[0]];B=[1]
        for j in range(3):A.extend(F[:,j]-D*weights[j])
        for j in range(5):A.extend(F[:,3+j]-2*inside[j][2]*N)
        for j in range(3):
            temp=mul(F[:,8+j]-12*N,[6,1])
            temp[:-1]-=2*F[:,11+j]
            A.extend(temp)
        B.extend([0]*(len(A)-1))
        res=linprog([0]*(size-degree)+[1]*degree,A_eq=A,b_eq=B)
        print(degree,res.message,flush=True)
        if res.success:break
    if not res.success:return
    from fractions import Fraction
    R=[Fraction(float(x)).limit_denominator(10**6) for x in res.x]
    for r,b in zip(A,B):assert sum(int(j)*x for j,x in zip(r,R))==b
    def encode(c):return [c.index(1),c[3:8]+[z*(1-v) for z,v in zip(c[8:11],c[11:14])]]
    W=[]
    print('multiplier',list(map(str,R[-degree:])))
    for i,c in enumerate(cols):
        p=list(map(str,R[i:-degree:len(cols)]))
        if any(z!='0' for z in p):W.append(encode(c)+[p])
    for v in W:print(*v)
    Path('cert/conditional_family.json').write_text(json.dumps({'inside':inside,'outer':outer,'mass':weights,'patterns':O,'rows':W,'multiplier':list(map(str,R[-degree:]))},separators=(',',':'))+'\n')

if __name__=='__main__':main()
