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

from collections import defaultdict
from functools import cache
from pathlib import Path
def read_overlaps(stars):
    rows={}
    images=defaultdict(list)
    for line in Path('subset-check.txt').read_text().splitlines():
        tag,*rest=line.split()
        i,*data=map(int,rest)
        if tag=='T':
            need(i not in rows and len(data)==21,'missing vertex')
            rows[i]=data
        else:
            need(tag=='U','overlap identifier')
            code,mask=data
            images[code].append((i,mask))
    records=[]
    for i,g in enumerate(stars):
        low=sum(x.bit_count() for x in g)-210
        slots=sum(bool(images[k]) for k in rows[i])
        blue=sum(g[v].bit_count()==10 and any(h in regular for h,_ in images[k])
                 for v,k in enumerate(rows[i]))
        red=len({setid for h in regular for k in rows[h]
                 for j,setid in images[k] if j==i})
        records.append((low,slots,blue,red))
        print('graph',i,low,slots,blue,red)
    return records

@cache
def local(r,b):
    # Enumerate T and O directly, recovering the actual required sum at the root.
    a=r-b
    options=set()
    for low,slots,B,J in records:
        for t in range(min(b,22)):
            for o in range(min(21-t,a,slots)+1):
                if 21-t-o>45-r:continue
                s=b-a-2*(t-o)
                if s>r or not 0<=s-low<=14:continue
                bound=r+low+3*s-12
                if max(2*o,10*(t-o)-38)>bound:continue
                options.add((o,s,low,min(B,o),min(J,a-o)))
    return options

def audit_case(r,p,z,w):
    q=r-p
    def at_root(first):
        side,op=(p,q) if first else (q,p)
        for o,s,l,blue,red in local(r,side):
            if s==0 and (z==0 or not first):continue
            if first:
                xt=w[6]*min(s,q)
                extra=w[3]-w[4]-w[12]*(q-o)-w[13]*o if s==0 else 0
            else:
                if blue+red<z:continue
                xt=w[7]*min(s,p-z)
                extra=w[12]*blue+w[13]*red
            yield (w[0]-w[10]+w[11])*s+w[1]*o+w[2]*s*(s+2)+xt+extra+\
                w[8]*min(l,o)+w[9]*min(s-l,op-o)
    lhs=0
    for flag,n in [(True,p),(False,q)]:
        if n==0:continue
        top=max(at_root(flag),default=None)
        if top is None:return 0
        lhs+=n*top
    lhs+=(45-r)*max(s*w[0]+s*s*w[2]-int(not s)*w[5] for s in range(0,min(16,r)+1,2))
    mass=3*r//2
    lhs+=mass*max(0,w[10]-2*w[11]+max(-8*w[2],8*w[2]-sum(w[6:10])))
    perf=45 if z==0 else 21 if z==1 else 10 if z<=11 else 1 if z<=22 else 0
    rhs=3*r*w[0]+p*q*w[1]+(48*r-(p-q)**2)*w[2]+z*(w[3]-w[4])-perf*w[5]-mass*w[10]
    need(rhs>lhs,('insufficient gap',r,p,z,rhs,lhs))
    return rhs-lhs

need(max(audit('rate5.cert',5,1))<=19,'Gram upper constant')
stars=[list(map(int,s.split()[1:])) for s in open('discovery18.txt')]
regular={i for i,g in enumerate(stars) if all(v.bit_count()==10 for v in g)}
records=read_overlaps(stars)
multipliers=[]
by_case={}
for entry in Path('choices.cert').read_text().splitlines():
    tag,*line=entry.split()
    row=tuple(map(int,line))
    if tag=='W':
        need(len(row)==14 and min(row[3:])>=0,'bad sign')
        multipliers.append(row)
        continue
    need(tag=='P','record type')
    r,p,a,b,k=row
    need(-1<=k<len(multipliers) and a<=b,'invalid key')
    for z in range(a,b+1):
        need((r,p,z) not in by_case,'duplicate case')
        by_case[r,p,z]=k
gaps=[]
for p in range(46):
    for q in range(45-p):
        if (p+q)%2 or not p+q:continue
        for z in range(0 if p>=q else 1,p+1):
            idx=by_case.pop((p+q,p,z))
            gaps.append(audit_case(p+q,p,z,(0,)*14 if idx==-1 else multipliers[idx]))
need(not by_case and len(gaps)==8118,'coverage')
print('VERIFIED separately',len(gaps),'choices, empty',gaps.count(0),'smallest strict gap',min(x for x in gaps if x))
