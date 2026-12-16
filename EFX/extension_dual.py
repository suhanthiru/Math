"""Alternative proof by nonnegative combinations using Atashbar's determinant routine."""
from atashbar.verify2 import E, add_normal, holds_on_region, read_alloc

def check(data,m,ratio,threshold):
    if not __debug__: raise RuntimeError("enable assertions for upstream routines")
    assert set(data)=={'n','m','tree'} and data['n']==4 and tuple(data['m'])==m
    forced={k for k in range(3) if m[k]>=threshold}
    root=E
    for t in sorted(forced):
        for other in range(3):
            if t!=other:
                normal=tuple(ratio*int(j==t)-int(j==other) for j in range(3))
                root=add_normal(root,normal)
    stack=[(data['tree'],(root,)*4,0)]
    leaves=conditions=depth=0
    while stack:
        node,box,d=stack.pop()
        depth=max(depth,d)
        if node[0]=='S':
            _,i,cut,yes,no=node
            assert type(i)==int and i in range(4)
            assert len(cut)==3 and all(type(t)==int for t in cut)
            for sign,child in [(1,yes),(-1,no)]:
                branch=add_normal(box[i],tuple(sign*x for x in cut))
                stack.append((child,box[:i]+(branch,)+box[i+1:],d+1))
        else:
            assert node[0]=='L'
            alloc=read_alloc(node,4,m)
            leaves+=1
            for j,b in enumerate(alloc):
                for t in forced.union(k for k,n in enumerate(b) if n):
                    trimmed=list(b)
                    trimmed[t]-=1
                    for i,x in enumerate(alloc):
                        if i!=j:
                            need=tuple(a-z for a,z in zip(x,trimmed))
                            assert holds_on_region(need,box[i]),(m,i,j,t,alloc)
                            conditions+=1
    return leaves,conditions,depth
