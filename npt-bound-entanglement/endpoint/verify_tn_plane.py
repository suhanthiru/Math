"""Integer tests for the tripartite total variation and trace-norm proof.
Requires only Python. All six entries are compared as signed variables.
"""
from itertools import product, permutations
from fractions import Fraction as F

def bit(v): return tuple(int(i==v) for i in range(10))
def plus(*v):return tuple(sum(z) for z in zip(*v))
def minus(v):return tuple(-t for t in v)
def sub(v,*w):return plus(v,*map(minus,w))
def coverage():
    x,y,h,l=[bit(i) for i in range(3)],[bit(i) for i in range(3,6)],bit(6),[bit(i) for i in range(7,10)]
    a=[sub(h,w) for w in y]
    b=[sub(plus(*y),y[i],h,x[i]) for i in range(3)]
    zero=(0,)*10
    for mask in product(range(4),repeat=3):
        i,j,k=sorted(range(3),key=lambda i:-mask[i])
        m=mask[i],mask[j],mask[k]
        v=[(zero,a[z],b[z],plus(a[z],b[z]))[t] for z,t in enumerate(mask)]
        target=sub(plus(*l),*v)
        if m[0]<3:
            r=[sub(l[z],v[z]) for z in range(3)]
        elif m[2]==3:
            r=[sub(l[i],sub(y[k],x[i])),sub(l[j],sub(y[i],x[j])),sub(l[k],sub(y[j],x[k]))]
        elif m[1]==3:
            r=[sub(l[i],sub(y[k],x[i])),sub(l[j],sub(y[k],x[j])),sub(l[k],v[k])]
        elif m[1]==2:
            r=[sub(l[i],b[i]),sub(l[j],sub(y[k],x[j])),sub(l[k],v[k])]
        elif m[1:]==(1,1):
            r=[sub(l[i],sub(h,x[i])),sub(l[i],a[i]),sub(plus(l[j],l[k]),l[i])]
        elif m[1:]==(1,0):
            r=[sub(l[j],sub(y[k],x[i])),sub(l[i],a[i]),l[k]]
        else:
            assert m[1:]==(0,0)
            r=[sub(l[i],a[i]),sub(l[i],b[i]),sub(plus(l[j],l[k]),l[i])]
        assert plus(*r)==target,mask
        admissible=set(l)
        for i,j,k in permutations(range(3)):
            for c in (a[i],b[i],sub(h,x[i]),sub(y[k],x[i]),sub(y[j],x[k])):
                admissible.add(sub(l[i],c))
            admissible.add(sub(plus(l[j],l[k]),l[i]))
        assert all(v in admissible for v in r),mask
    print('signed subset inequalities',4**3,'nonzero coefficient residuals',0)

def swaps(u,v):
    out=[]
    for w in range(8):
        z=0
        for i,j in product(range(8),repeat=2):
            k=(i^j)&w
            z+=u[i]*v[j]*u[i^k]*v[j^k]
        out.append(z)
    return out
def traces(u,v):
    h=swaps(u,v)
    return [sum((-1)**(s^w).bit_count()*h[7^w] for w in range(8) if (s&w)==w) for s in range(8)]
def example():
    u=(0,-1,1,1,1,-2,2,3)
    v=(0,-1,1,-1,1,2,-2,3)
    assert sum(x*x for x in u)==sum(x*x for x in v)==21
    t=traces(u,v);a=traces(u,u);b=traces(v,v)
    assert t==[9,118,118,-10,-2,86,86,36]
    assert a==b==[441,-130,-130,250,-10,10,10,0]
    assert -t[3]-t[4]==12 and -a[4]==10
    assert sum(abs(x) for x in t)==465<981==sum(abs(x) for x in a)
    print('two-level example t*441',t)
    print('complementary-pair deficit',F(2,441),'whole sum',F(465,441),'upper bound',F(981,441))
if __name__=='__main__':
    assert __debug__
    coverage()
    example()
