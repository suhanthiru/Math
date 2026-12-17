"""Rebuild eligible D labels, check the shard footer, and inspect all accepted leaves.
This is an integrity and graph check. Full verification compares both enumerations.
Run inside glue45/ten as python3 -B checkshard.py 17g0 0.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys
from reconcile import check,parse,labelled
from inspect22 import matrix,bareiss
from math import isqrt

def private(m,r):
    out=[]
    for index,b in enumerate(Path('../regular/r44_11.g6').read_bytes().splitlines()):
        check(len(b)==11 and b[0]==74 and (b[-1]-63)&31==0,'incorrect g6 input')
        a=[v-63 for v in b[1:]]
        if sum(map(int.bit_count,a))!=m+10:continue
        d=[0]*11
        for j in range(1,11):
            for i in range(j):
                k=j*(j-1)//2+i
                if a[k//6]>>(5-k%6)&1:d[i]+=1;d[j]+=1
        if sum((v-4)*(v-5) for v in d)+r<=5*(m-15):out.append(index)
    return out

def links(m,r,code):
    cs=[]
    for line in Path('../r35.txt').read_text().splitlines():
        n,*row=map(int,line.split())
        if n==10:cs.append(row)
    check(len(cs)==313,'link size')
    ans=[]
    for i,row in enumerate(cs):
        d=list(map(int.bit_count,row))
        if min(d)>=2 and sum(d)==2*m and d.count(2)==r:ans.append(i)
    if code.startswith('17g'):
        order=[284,289,275,287,298,304,306,311,202,283,286,288,290,297,285,296]
        check(sorted(order)==ans,'rank cover')
        k=int(code[-1])*4
        ans=sorted(order[k:k+4])
    return ans

def good(g):
    for i in range(22):
        check(not(g[i]>>i&1) and 0<=g[i]<1<<22 and g[i].bit_count()==10,'loop or degree')
        for j in range(i):check(g[i]>>j&1==g[j]>>i&1,'asymmetry')
    h=[(1<<22)-1-v-(1<<i) for i,v in enumerate(g)]
    for a,n in [(g,4),(h,5)]:
        for s in combinations(range(22),n):
            if all(a[i]>>j&1 for i,j in combinations(s,2)):raise ArithmeticError('forbidden clique')
    d=bareiss(matrix(g))
    return d

def inspect(code,slot):
    check(code in ('15','16','17g0','17g1','17g2','17g3','116','117','118','216','217','218'),'invalid state')
    check(0<=slot<12,'invalid slot')
    r,m=divmod(int(code.split('g')[0]),100)
    src=Path(f'audit{code}_{slot}_{slot+1}.rows')
    data=src.read_bytes()
    check(data.endswith(b'\n'),'incomplete file')
    *records,footer=data.decode('ascii').splitlines()
    mark,name,*info=footer.split()
    check((mark,name)==('Z',code),'missing or misplaced footer')
    lo,hi,number,want,cols,n,calls,found=map(int,info)
    check((lo,hi)==(slot,slot+1),'slot mismatch')
    all_d=private(m,r)
    full=set(all_d[slot::12])
    root=links(m,r,code)
    check((number,want,cols)==(len(all_d),len(full),len(root)),'class totals')
    results={}
    graphs=set()
    raw=Counter()
    for s in records:
        tag,value=s.split(' ',1)
        if tag=='D':
            no,row=parse(value)
            check(no not in results and len(row) in (0,cols),'repeated D or wrong columns')
            results[no]=row
        else:
            check(tag=='G','unknown line')
            v=labelled(value)
            check(v not in graphs and v[2] in root and v[3] in results,'wrong graph index')
            graphs.add(v);raw[v[2],v[3]]+=1
    check(set(results)==full,'private graph coverage')
    totals=[sum(len(s) for s in results.values()),sum(x[0] for v in results.values() for x in v),len(graphs)]
    check(totals==[n,calls,found],'counter disagreement')
    labels=Counter()
    for no,u in results.items():
        for i,vals in zip(root,u):
            if vals[2]:labels[i,no]=vals[2]
    check(labels==raw,'unmatched labelled graph')
    hard=0
    for v in sorted(graphs):
        det=good(v[4:])
        if det>=0 and isqrt(det)**2==det:
            print('FLAG possible square or singular matrix',v[2:4],det)
            hard+=1
    if code=='15' and slot==0:
        known={int(v.split()[0]):parse(v)[1] for v in Path('state15.counts').read_text().splitlines()}
        check((n,calls,found)==(1140,15907766,0) and want==322,'control totals')
        check(results=={i:known[i] for i in full},'control differs from C++')
        print('PASSED CONTROL all 322 records exactly match the C++ enumeration')
    print('INTEGRITY PASSED',code,slot,'D',want,'pairs',n,'nodes',calls,'labelled',found,'possible squares',hard)
if __name__=='__main__':
    inspect(sys.argv[1],int(sys.argv[2]))
