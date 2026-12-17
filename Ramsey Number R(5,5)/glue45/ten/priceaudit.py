"""Standard-library integer check of the price tables, independent of the solver.
The host census and set of successful order-21 leaves are obligations of the
search replay. This script decodes the inputs, and repeats the isomorphism quotient.
"""
import sys
from fractions import Fraction
from itertools import combinations
from collections import defaultdict
from pathlib import Path

def need(p,why):
    if not p:raise ValueError(why)

def decode(s,n):
    need(ord(s[0])-63==n,'bad order')
    data=''.join(format(ord(x)-63,'06b') for x in s[1:])
    m=n*(n-1)//2
    need(m<=len(data)<m+6 and set(data[m:])<={'0'},'bad padding')
    return tuple(sum(1<<j for j in range(n) if j!=i and
        data[max(i,j)*(max(i,j)-1)//2+min(i,j)]=='1') for i in range(n))

def raw(n,e,target,kept):
    lines=Path(f'r45{n}.{e}.raw').read_text().splitlines()
    need(len(lines)==target,'census length')
    good=[]
    for row in lines:
        g=decode(row,n)
        deg=list(map(int.bit_count,g))
        need(sum(deg)==2*e,'bad edge count')
        if min(deg)>=10:good.append(g)
    need(len(good)==kept,'size of filter')
    return good

def colours(g):
    return [tuple(sorted(((a>>j&1),(a&b).bit_count()) for j,b in enumerate(g))) for a in g]

def matches(g,h,x,y):
    # Full backtracking, with every candidate edge checked against prior images.
    lists=[[j for j,u in enumerate(y) if u==a] for a in x]
    order=sorted(range(len(g)),key=lambda i:len(lists[i]))
    used={}
    def visit(k):
        if k==len(g):return True
        i=order[k]
        for j in lists[i]:
            if j in used:continue
            if any((g[i]>>a&1)!=(h[j]>>b&1) for b,a in used.items()):continue
            used[j]=i
            if visit(k+1):return True
            del used[j]
        return False
    return visit(0)

def low():
    out=raw(21,106,10188,103)+raw(21,107,31,5)
    groups=defaultdict(list)
    a=[]
    for row in Path('regular21.txt').read_text().splitlines():
        n,k,u,v,*z=map(int,row.split())
        need(n==21 and k==10 and len(z)==21 and all(t.bit_count()==10 for t in z),'bad terminal')
        a.append(tuple(z))
    for g in sorted(a):
        v=colours(g)
        bucket=groups[tuple(sorted(v))]
        if any(matches(g,h,v,w) for h,w in bucket):continue
        bucket.append((g,v))
        out.append(g)
    print(len(a),'regular leaves,',len(out)-108,'classes',flush=True)
    return out

def line(src,key):
    tag,*nums=src.readline().split()
    need(tag==key,'record tag')
    return tuple(map(int,nums))

def price(src,g,a,b,penalty,goal):
    n=len(g);m=44-n
    need(line(src,'G')==g,'graph mismatch')
    [k]=line(src,'W')
    need(0<k<=2048,'bad vector count')
    p=[[0 if i==j else 1-2*(g[i]>>j&1) for j in range(n)] for i in range(n)]
    need(p==list(map(list,zip(*p))),'asymmetry')
    mark=[v.bit_count()-10 for v in g]
    charge=[a+b*v for v in mark]
    c=0;linear=[0]*n
    edges=dict.fromkeys(combinations(range(n),2),0)
    for _ in range(k):
        w,*x,h=map(int,src.readline().split())
        need(w>0 and len(x)==n,'invalid vector')
        t=[sum(v*z for v,z in zip(row,x)) for row in p]
        c+=w*(45*sum(v*v for v in x)-2*sum(x)**2-sum(v*v for v in t)+
              2*h*sum(v*(22-n+2*d) for d,v in zip(mark,x))+
              m*(h*h-(sum(x)+h)%2))
        for i in range(n):linear[i]+=4*w*x[i]*(h-t[i])
        for i,j in edges:edges[i,j]+=8*w*x[i]*x[j]
    lo=max(1,max(edges.values()))
    endpoints={Fraction(lo)}
    for z,r in zip(linear,charge):
        for q in (r,r+penalty):
            if q>0 and -z>q*lo:endpoints.add(Fraction(-z,q))
    def exact(q):
        num=q.numerator;den=q.denominator
        need(num>=lo*den,'edge price too low')
        val=den*c
        for z,r in zip(linear,charge):
            val+=max(sign*(den*z+num*r)-num*penalty*(sign<0) for sign in (-1,0,1))
        return val//num
    achieved=min(map(exact,endpoints))
    need(achieved<=goal,f'price {achieved} exceeds {goal}')
    return k,achieved

def check23():
    count=nv=0
    with open('rate23.cert') as src:
        for e,total,num,prices in [(121,119,63,[(1,0,-7),(1,1,-4),(2,1,-2)]),
                                    (122,2,2,[(1,0,-11),(1,1,-11),(1,2,-11),(2,1,-14)])]:
            for i,g in enumerate(raw(23,e,total,num)):
                for a,b,t in prices:
                    need(line(src,'P')==(e,i,a,b,0,t),'wrong high price')
                    k,q=price(src,g,a,b,0,t);count+=1;nv+=k
        need(not src.read(),'extra high record')
    print('VERIFIED order 23,',count,'prices,',nv,'vectors',flush=True)
def check21():
    graphs=low()
    costs=[];doubles=[];nv=0
    with open('rate21.cert') as src:
        for i,g in enumerate(graphs):
            special=max(map(int.bit_count,g))==12
            k,q=price(src,g,5,0,1,7 if special else 19)
            costs.append(q);nv+=k
            if special:doubles.append((i,q))
        need(not src.read(),'extra low record')
    need(len(doubles)==1,'double mark count')
    print('VERIFIED order 21,',len(graphs),'prices,',nv,'vectors, maximum',max(costs),'double mark',doubles,flush=True)
if __name__=='__main__':
    check23()
    if '--high' not in sys.argv:check21()
