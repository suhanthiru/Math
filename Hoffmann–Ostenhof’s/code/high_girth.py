"""Finite witnesses for the arbitrarily high girth construction.
All positive tests are certified by edge values, with direct verification.
The two K5 levels use only equality patterns on incident labels.
"""
from itertools import combinations,product
from pathlib import Path
from collections import Counter,defaultdict
import json
from flows import flow,valid

C=(1,2,3)

def need(p,*args):
    if not p:raise ValueError(args)

def orbit(t):
    seen={0:0}
    return tuple(seen.setdefault(x,len(seen))for x in t)

def string(t):return ''.join(map(str,t))

def total(t):
    v=0
    for x in t:v^=x
    return v

def heawood():
    # Difference-set presentation, seven points and seven lines.
    D=[(i,7+j)for i,j in product(range(7),repeat=2)if (i-j)%7 in (0,1,3)]
    u,v,w=0,7,1
    idx=[[k for k,e in enumerate(D)if a in e and b not in e]for a,b in [(u,v),(w,v)]]
    a=next(k for k,e in enumerate(D)if v in e and u not in e and w not in e)
    # Perfect matchings covering the two specified edges and the middle stub.
    T=[]
    for x,y in product(*idx):
        match=[]
        def rec(k):
            if k==7:return True
            for i,(p,l) in enumerate(D):
                if p!=k or any(D[j][1]==l for j in match):continue
                if any(D[j][0]==p and j!=i for j in [x,y,a]):continue
                match.append(i)
                if rec(k+1):return True
                match.pop()
            return False
        need(rec(0) and {a,x,y}.issubset(match))
        need(sorted(t for i in match for t in D[i])==list(range(14)))
        T.append([x,y,match])
    need(len(T)==4)
    print('Heawood cross matchings',T,flush=True)
    return dict(edges=D,path=[u,v,w],middle=a,choices=T)

K=list(combinations(range(5),2))+[(i,5)for i in range(5)]
S=[[k for k,e in enumerate(K)if i in e]for i in range(5)]
special=[K.index(tuple(sorted((i,(i+1)%5))))for i in range(5)]

def local(i,level,h):
    """Possible words in increasing order of incident edge number.
    At the first level, queries can prescribe the unknown orbit
    arising upon deletion in a primitive piece or at one of its ports.
    """
    for w in product(*[(0,) if k==h else C for k in S[i]]):
        if total(w):continue
        if level==1:
            if h in S[i]:
                if len(set(w))!=3:continue
            elif w.count(w[S[i].index(special[i])])!=3:continue
        yield w

def pattern_set(i,level,h):
    return sorted(set(orbit(w)for w in local(i,level,h)))

def requests():
    targets=pattern_set(0,2,None)
    # At vertex 0 the external edge is listed last. The external
    # word itself has the same zero first.
    holed=[(0,)+p[:4] for p in pattern_set(0,2,10)]
    need(len(targets)==10 and len(holed)==4)
    for t in targets:yield 1,None,{},t,'base'
    for a in pattern_set(0,1,None):yield 1,None,{0:a},None,'internal'
    for j in [1,2]:
        h=K.index((0,j))
        for a,b in product(pattern_set(0,1,h),pattern_set(j,1,h)):
            yield 1,h,{0:a,j:b},None,'link'
    for a,t in product(pattern_set(0,1,10),holed):yield 1,10,{0:a},t,'port'
    for t in targets:
        yield 2,None,{},t,'base'
        for a in targets:yield 2,None,{0:a},t,'internal'
        yield 2,0,{},t,'link'
    for t in holed:yield 2,10,{},t,'port'

def k5():
    T=[];counter=Counter()
    for level,h,forced,t,kind in requests():
        vals=[None]*15
        B=[[w for w in local(i,level,h) if (t is None or w[-1]==t[i]) and
            (i not in forced or orbit(w)==forced[i])]for i in range(5)]
        def rec(i):
            if i==5:return True
            for w in B[i]:
                if any(w[j]!=vals[S[i][j]]for j in range(i)):continue
                for k,x in zip(S[i][i:],w[i:]):vals[k]=x
                if rec(i+1):return True
            return False
        need(rec(0),level,h,forced,t,kind)
        need(t is None or tuple(vals[10:])==t)
        need([k for k,x in enumerate(vals)if not x]==([] if h is None else [h]))
        for i in range(5):
            w=tuple(vals[k]for k in S[i])
            need(total(w)==0 and (i not in forced or orbit(w)==forced[i]))
            if level==1:
                if h in S[i]:need(sorted(Counter(w).values())==[1,2,2])
                else:need(w.count(vals[special[i]])==3)
        T.append([level,kind,h,{str(i):string(w)for i,w in forced.items()},
                  None if t is None else string(t), string(vals)])
        counter[level,kind]+=1
    print('Two K5 levels',dict(counter),flush=True)
    need(len(T)==170)
    return dict(edges=K,stars=S,special=special,rows=T)

P=[(a,b)for a,b in combinations([10*i+j for i,j in combinations(range(1,6),2)],2)
   if not set(str(a))&set(str(b))]

def core():
    vertices={(r,p)for r in range(3)for e in P for p in e}
    vertices-={(r,p) for r in (0,2)for p in (12,13,14)}
    d={v:i for i,v in enumerate(sorted(vertices))}
    for i,v in enumerate([12,34,13,24]):d[2*(i//2),13+i%2]=d[1,v]
    E=[];pins=[]
    for r in range(3):
        for a,b in P:
            if r==1 and (a,b)in[(12,34),(13,24)]:continue
            if (r,a)not in d:pins.append(d[r,b]);continue
            E.append((d[r,a],d[r,b]))
    need(len(vertices)==24 and len(E)==37 and pins==[4,5,6,21,22,23])
    return E,pins

def core_witnesses():
    E,p=core();T=[]
    for h in [None]+list(range(43)):
        a=[1]*6
        if h is not None and h>=37:
            k=h-37
            a[k//3*3:k//3*3+3]=[2,3]
            a.insert(k,0)
        hole=h if h is not None and h<37 else None
        f=flow(24,E,hole,zip(p,a))
        need(valid(24,E,f,hole,zip(p,a)),h,a)
        T.append([h,string(f+tuple(a))])
    print('Petersen assembly',len(T),'witnesses',flush=True)
    return dict(edges=E,ports=p,rows=T)

W=list(combinations(range(4),2))+[(2,3)]
Q=[0,0,2,1,1,3]

def connector():
    # All nonzero-transmission triples on both ends, optionally a hole.
    T=[]
    for h in [None]+list(range(13)):
        for p in product(*[(0,) if h==i else C for i in range(7,13)]):
            if total(p) or total(p[:3])==0:continue
            internal=h if h is not None and h<7 else None
            f=flow(4,W,internal,zip(Q,p))
            need(valid(4,W,f,internal,zip(Q,p)),'adapter',h,p)
            T.append([h,string(f+p)])
    print('End connector',len(T),'witnesses',flush=True)
    return dict(edges=W,ports=Q,rows=T)

def scaffold():
    E,p=core()
    pins=[]
    for j in range(2):
        z=24+4*j
        E.extend((z+a,z+b)for a,b in W)
        E.extend((z+r,v)for r,v in zip(Q[:3],p[3*j:3*j+3]))
        pins.extend(z+r for r in Q[3:])
    return E,pins

def boundaries():
    E,p=scaffold()
    deg=Counter(p+[i for e in E for i in e])
    large=sorted(i for i,d in deg.items()if d==5)
    need(len(large)==12 and len(deg)==32 and all(d in (3,5)for d in deg.values()))
    small=set(deg)-set(large)
    F=[e for e in E if set(e)<=small]
    need(len(F)==17)
    # The 20 cubic vertices induce three trees. Each vertex is joined
    # by at most one edge to any one prescribed high-degree vertex.
    need(len(set(tuple(sorted(e))for e in E if set(e)&small))==len(F)+
         sum(len(set(e)&small)==1 for e in E))
    todo=small.copy();lengths=[]
    while todo:
        q=[min(todo)];todo.remove(q[0])
        for v in q:
            for a,b in F:
                if v not in (a,b):continue
                u=a^b^v
                if u in todo:q.append(u);todo.remove(u)
        lengths.append(len(q))
    need(sorted(lengths)==[6,7,7])
    # It suffices to connect a single high-degree vertex to the six
    # ports by five paths and a fixed vertex to every other by three.
    def paths(n,links,x,y,count):
        adj=[[]for _ in range(n)]
        for k,(u,v) in enumerate(links):
            adj[u].append((k,v,1));adj[v].append((k,u,-1))
        a=[0]*len(links)
        def route(t):
            q=[x];prev={x:None}
            for v in q:
                for k,w,s in adj[v]:
                    if a[k]*s<t and w not in prev:prev[w]=(v,k,s);q.append(w)
                if y in prev:break
            need(y in prev,x,y,t,a)
            v=y;out=[]
            while v!=x:
                u,k,s=prev[v];a[k]+=s;out.append(k);v=u
            return out[::-1]
        for _ in range(count):route(1)
        a[:]=[-z for z in a]
        R=[route(0)for _ in range(count)]
        seen=set()
        for r in R:
            v=x
            for k in r:
                need(k not in seen and v in links[k]);seen.add(k)
                v^=links[k][0]^links[k][1]
            need(v==y)
        return R
    A=[paths(32,E,0,i,3)for i in range(1,32)]
    B=[paths(33,E+[(v,32)for v in p],i,32,5)for i in large]
    print('Scaffold',len(E),'edges, pins',p,'large vertices',large,'paths',3*len(A)+5*len(B))
    return dict(edges=E,ports=p,large=large,internal=A,outside=B)

def main():
    cert=dict(heawood=heawood(),k5=k5(),core=core_witnesses(),adapter=connector(),
              scaffold=boundaries())
    Path('certificates/high_girth.json').write_bytes((json.dumps(cert,separators=(',',':'))+'\n').encode('ascii'))

if __name__=='__main__':main()
