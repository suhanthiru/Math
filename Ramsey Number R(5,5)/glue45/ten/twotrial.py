from twosift import *
def variants(u,v,w):
    from itertools import product
    shift=lambda l:sum(1 if x>0 else -1 for x in l if x%2==0)
    j=shift(v)-shift(u);t=sum(x%2 for x in w)
    for signs in product([-1,1],repeat=t) if t<12 else []:
        if sum(signs)!=j:continue
        it=iter(signs)
        r=tuple(m*next(it) if m%2 else m for m in w)
        if any(r[i]==-r[i+1]<0 for i in range(len(r)-1)):continue
        yield r
    if t>=12:print('large',t)
def matrix(e,u,v,w):
    n=2+sum(map(abs,u+v+w))
    a=[[0]*n for i in range(n)]
    a[0][1]=a[1][0]=e
    p=2
    for s,t,L in [(0,0,u),(1,1,v),(0,1,w)]:
        for r in L:
            q=s;z=1 if r>0 else -1
            for x in [*range(p,p+abs(r)),t]:
                assert a[q][x]==0 and q!=x
                a[q][x]=a[x][q]=z;q=x;z=-z
            p+=abs(r)
    assert all(sum(row)==0 for row in a)
    return a
def test(a,ext):
    n=len(a)
    A=[[(j,x) for j,x in enumerate(row) if x] for row in a]
    def step(g):
        return [[sum(z*t[j] for j,z in r) for t in g] for r in A]
    p=[[[int(i==j) for j in range(n)] for i in range(n)],a]
    for m in range(1,9):
        while len(p)<=m*2+1:p.append(step(p[-1]))
        for i in [0,1]:
            demand=45*p[m*2][i][i]+4*p[m*2+1][i][i]
            mx=sum((sum(map(abs,r))-abs(r[i]))**2 for r in p[m])+ext*(4**m)
            if demand>mx:return m
    return 0
def go():
    stats=Counter()
    for line in open('twocore.open'):
        if not line.endswith('\n'):break
        e,u,v,w=readrow(line)
        if not energy(e,u,v,w):continue
        for q in sqclass(e,u,v,w):
            for ww in variants(u,v,w):
                a=matrix(e,u,v,ww)
                ext=45-len(a)
                ext=max([0]+[i for i in range(4,ext+1,2) if i>=10 or (i%4==0)==bool(q) or i==8])
                which=test(a,ext)
                stats[which]+=1
                if not which:print(len(a),ext,e,u,v,ww)
    print(stats)
if __name__=='__main__':go()
