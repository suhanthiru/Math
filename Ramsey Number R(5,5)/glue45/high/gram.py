"""Exact replay of the integral Gram certificates. Standard library only.
No LP, eigensolver, numerical tolerance or third-party arithmetic.
"""
from fractions import Fraction
from itertools import combinations
import sys
def need(cond,msg):
    if not cond:raise ValueError(msg)
def parse(file,tag):
    line=file.readline().split()
    need(line and line[0]==tag,'record tag')
    return list(map(int,line[1:]))
def check(f,raw,mu,penalty):
    g=parse(f,'G')
    n=21
    need([n,*g]==raw,'wrong graph or order')
    s=[[0 if i==j else 1-2*((g[i]>>j)&1) for j in range(n)] for i in range(n)]
    degree=[r.bit_count() for r in g]
    need(s==[list(row) for row in zip(*s)],'asymmetry')
    [number]=parse(f,'W')
    c=0
    lin=[0]*n
    pairs={k:0 for k in combinations(range(n),2)}
    for _ in range(number):
        w,*v,y=map(int,f.readline().split())
        need(w>0 and len(v)==n,'invalid witness')
        t=[sum(b*d for b,d in zip(row,v)) for row in s]
        # Signed sum of known contributions, less the parity lower bound
        # for the 23 unknown entries of the weighted row.
        c+=w*(45*sum(x*x for x in v)-2*sum(v)**2-sum(x*x for x in t)
            +2*y*sum(x*(2*d-19) for x,d in zip(v,degree))
            +23*(y*y-(sum(v)+y)%2))
        for j in range(n):lin[j]+=4*w*v[j]*(y-t[j])
        for i,j in pairs:pairs[i,j]+=8*w*v[i]*v[j]
    q0=max(1,max(pairs.values()))
    # Select a positive rational multiplier at an endpoint of a linear interval.
    # Only the single inequality at this specific q needs to be checked.
    candidates={Fraction(q0)}
    for z in lin:
        for m in (mu,mu+penalty):
            if m and -z>m*q0:candidates.add(Fraction(-z,m))
    def estimate(q):
        return (c+sum(max(0,z+mu*q,-z-(mu+penalty)*q) for z in lin))/q
    best=min(candidates,key=estimate)
    num,den=best.numerator,best.denominator
    need(num>0 and all(den*a<=num for a in pairs.values()),'invalid edge price')
    bound=den*c+sum(max(0,den*z+mu*num,-den*z-(mu+penalty)*num) for z in lin)
    return bound//num,number,str(best)
def audit(name,mu,penalty):
    data=[list(map(int,s.split())) for s in open('discovery18.txt')]
    need(len(data)==24,'expected 24 links')
    total=0
    with open(name) as f:
        out=[]
        for j,g in enumerate(data):
            result=check(f,g,mu,penalty);out.append(result[0]);total+=result[1]
        need(not f.read().strip(),'trailing certificate')
    print(name,'vectors',total,'upper constants',out,flush=True)
    return out
if __name__=='__main__':
    need(max(audit('dual1.cert',2,0))<=8,'price two failed')
    for slope in map(int,sys.argv[1:]):audit(f'rate{slope}.cert',slope,1)
    print('VERIFIED F + 2(O - T) >= -8 on the supplied 24 graphs')
