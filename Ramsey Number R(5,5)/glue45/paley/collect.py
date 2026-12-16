"""Prepare the finite certificates from the discovery runs."""
from minimal import *
from fours import paley
def find():
    items={}
    for file in ['order4.log','order5.log','five.log','order6.log','exist.log','fromclaw.log']:
        for x in read(file):
            n=(len(x)-10)//2
            assert len(x)==10+2*n
            if int(x[n+7]):items[n,int(x[1])]=list(map(int,x[-n:]))
    for (n,w),s in list(items.items()):
        for k in range(1,n+1):
            for v in combinations(range(n),k):
                for order in permutations(v):
                    a=sub(w,order)
                    if a==key(k,a):
                        items.setdefault((k,a),[s[i] for i in order])
                        break
    return items
def matrix(n,w,sets):
    m=paley()+[0]*n
    for i,t in enumerate(sets):
        m[17+i]=t
        for j in range(17):
            if t>>j&1:m[j]|=1<<(17+i)
        for j in range(i):
            if not adj(w,i,j):m[17+i]|=1<<(17+j);m[17+j]|=1<<(17+i)
    return m
def g6(m):
    s=''.join(str((m[i]>>j)&1) for j in range(len(m)) for i in range(j))
    s+='0'*(-len(s)%6)
    return chr(63+len(m))+''.join(chr(63+int(s[k:k+6],2)) for k in range(0,len(s),6))
if __name__=='__main__':
    items=find()
    print('witnesses',Counter(n for n,w in items))
    bad={4:{63},5:{79,95,222,223,254,507},6:{3308,3447,3448,3452,3879,3885,3887,3948,3958,7915,7916}}
    out=[];graphs=[]
    for (n,w),sets in sorted(items.items()):
        out.append(f'Y {n} {w} '+' '.join(map(str,sets)))
        graphs.append(g6(matrix(n,w,sets)))
    for n,forbid in sorted(bad.items()):
        for w in sorted(forbid):out.append(f'N {n} {w}')
    Path('links17.cert').write_bytes(('\n'.join(out)+'\n').encode('ascii'))
    Path('links17.g6').write_bytes(('\n'.join(graphs)+'\n').encode('ascii'))
