"""Exact equality constraints of layer links."""
from layerlink import *
import itertools
@cache
def loopset(m):return sum(((m>>idx(i,i))&1)<<i for i in V)
def tag(m):return loopset(m).bit_count()-1
def link(a,i,j,masks):
    if i>j:i,j=j,i
    if i//3==j//3:return a[i//3]>>idx(i%3,j%3)&1
    return masks[i//3,j//3]>>(3*(i%3)+j%3)&1
def dirs(s):
    return tuple(3*((2*i)+((s>>i)&1)) for i in range(s.bit_length()+1))
def face(s,i,j,k):
    return edge(*(3*(2*(w//3)+((s>>(w//3))&1))+w%3 for w in [i,j,k]))
@cache
def layers(sign):
    return [m for m in rules(sign) if mass(m)>=4]
@cache
def masks(s,a,b,d):
    if d==6 and tag(a)*tag(b)!= -1:return ()
    out=[]
    for x in range(512):
        if x.bit_count()!=d:continue
        ok=True
        for i in V:
            for j in range(i,3):
                if a>>idx(i,j)&1:
                    for c in V:
                        if x>>(3*i+c)&1 and x>>(3*j+c)&1 and face(s,i,j,c+3):ok=False
                if b>>idx(i,j)&1:
                    for c in V:
                        if x>>(3*c+i)&1 and x>>(3*c+j)&1 and face(s,c,i+3,j+3):ok=False
                if not ok:break
            if not ok:break
        if ok:out.append(x)
    return tuple(out)
@cache
def triple(s,x,y,z):
    for a,b,c in product(V,repeat=3):
        if x>>(3*a+b)&1 and y>>(3*a+c)&1 and z>>(3*b+c)&1 and face(s,a,3+b,6+c):return False
    return True
def sigpair(s,i,j):return (s>>i&1)+2*(s>>j&1)
def study():
    raw=set()
    for s in range(4):
        for a,b in product(layers(s&1),layers(s>>1)):
            for x in masks(s,a,b,6):raw.add((s,a,b,x))
    with open('live2.txt') as f:
        pairs={tuple(map(int,t.split())) for t in f}
    assert pairs==raw
    log('heavy pairs',len(raw))
    count=Counter()
    for s,a,b,x in raw:
        assert tag(a)+tag(b)==0
        independent=[set(t) for r in range(7) for t in combinations(range(6),r)
                     if not any(link((a,b),i,j,{(0,1):x}) for i,j in combinations_with_replacement(t,2))]
        count[max(map(len,independent))]+=1
    log('independence',count)
    T=Counter()
    for s in range(8):
        for a in product(*[layers(s>>j&1) for j in V]):
            for p in V:
                args=[6 if r==p else 5 for r in V]
                choices=[masks(sigpair(s,i,j),a[i],a[j],q) for (i,j),q in zip(combinations(V,2),args)]
                for x,y,z in product(*choices):
                    if triple(s,x,y,z):T[mass(a[2-p]),p]+=1
    log('655 with symmetry',T)
if __name__=='__main__':study()
