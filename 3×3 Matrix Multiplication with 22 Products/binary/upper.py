"""Recover upper witnesses in trace order by projecting verified full schemes."""
from geo import *
from stats import reps
import json
def is484(t):
    # Rank two and the three linear maps have the same left and right kernel.
    # Only use as a fast screen. Always verify the resulting transporter.
    p,q,r=t
    return all(rank(z)==2 for z in t) and len(basis(f3(p)+f3(q)))==2 and len(basis(f3(tr(p))+f3(tr(q))))==2
def transporter(p,q,U):
    for g in GL:
        x=mul(g,p)
        y=mul(g,q)
        for h in GL:
            if mul(x,h) in U and mul(y,h) in U:return g,inv[h]
    raise ValueError((p,q,U))
def rotate(s,h):
    return [(z[h],z[h-2],z[h-1]) for z in s]
def target(x):
    # Rows indexed by B, columns by C. Little-endian 81-bit masks.
    return sum(1<<(9*(3*(y%3)+k)+3*k+y//3) for y in bits(x) for k in range(3))
def pair(b,c):
    return sum(c<<(9*j) for j in bits(b))
def verify(s,U):
    s=[(a,b,c) for a,b,c in s if a and a not in U]
    for x in perp(U):
        r=target(x)
        for a,b,c in s:
            if dot(a,x):r^=pair(b,c)
        assert r==0
    return s
def find():
    fix={484:[10,19,25],491:[84,163,247]}
    found={}
    for k,s in enumerate(reps()):
        for h,coords in enumerate(zip(*s)):
            for i in list(fix):
                r=2 if i==484 else 3
                pts=[x for x in coords if rank(x)==r]
                if not pts:continue
                def use(p,q):
                    g,j=transporter(p,q,fix[i])
                    w=[action(g,j,I,t) for t in rotate(s,h)]
                    v=verify(w,fix[i])
                    assert len(verify(w,[]))==23
                    print(i,k,h,p,q,g,j,len(v),flush=True)
                    data=dict(id=i,line=fix[i],record=k,rotation=h,g=g,j=j,terms=v)
                    Path(f'upper{i}.json').write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')
                    found[i]=len(v)
                if i not in found:use(pts[0],pts[0])
                if found[i]>21 and len(set(pts))<len(pts):
                    p=next(x for x in pts if pts.count(x)>1)
                    use(p,p)
                if found[i]==21:
                    del fix[i]
                    continue
                for p,q in permutations(pts,2):
                    if p==q or rank(p^q)!=r:continue
                    if i==484 and not is484((p,q,p^q)):continue
                    use(p,q)
                    del fix[i]
                    break
            if not fix:return
    print('best',found)
if __name__=='__main__':find()
