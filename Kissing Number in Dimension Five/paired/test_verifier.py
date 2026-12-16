"""Regression and rejection tests for verify_pairs.py. Run as a script."""
from fractions import Fraction as Q
from itertools import permutations,product
from functools import cache

import verify_pairs as v


def rejects(f,*args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def direct(blocks):
    F,E,c,G,F0=blocks
    # Direct recurrence on a rational Gram triple with distinct edge labels.
    @cache
    def projected(n,j,t,r):
        if j==0:
            return Q(1)
        if j==1:
            return t
        return ((2*j+n-4)*t*projected(n,j-1,t,r)-
                (j-1)*r*projected(n,j-2,t,r))/(j+n-3)

    @cache
    def ordered(a,b,h,x,y,z):
        value=G[a][b][h]
        for j in range(13):
            m=13-j
            bilinear=sum(F[a,j][b*m+i][h*m+k]*x**i*y**k for i,k in product(range(m),repeat=2))
            value+=bilinear*projected(4,j,z-x*y,(1-x*x)*(1-y*y))
        return value

    def score(a,b,x):
        value=F0[a][b]+sum(B[a][b]*projected(5,j,x,1) for j,B in E.items())
        if a==b==1:
            value+=sum(w*projected(5,j,x,1) for j,w in c.items())
        return value

    for name,p,scale,_ in v.polynomials(blocks):
        labels=list(map("PU".index,name.split()[0]))
        if len(labels)==2:
            a,b=labels
            x=Q(3,11)
            exact=score(a,b,x)+score(b,a,x)
            for i,k in [(a,b),(b,a)]:
                exact+=ordered(i,k,k,x,x,Q(1))+2*ordered(i,i,k,Q(1),x,x)
            args=(x,)
        else:
            if name.endswith("slice"):
                x=Q(-1,5)
                edges=(-x,x,Q(-1))
                args=(x,)
            else:
                edges=(Q(1,3),Q(1,5),Q(-1,4))
                args=edges
            exact=sum(ordered(labels[i],labels[j],labels[k],edges[k],edges[j],edges[i])
                      for i,j,k in permutations(range(3)))
        value=Q(sum(w*product_of_powers(args,exp) for exp,w in p.items()),scale)
        v.require(0<(-exact-value)*v.ROUND<10000,"wrong rounding envelope for "+name)
        print("direct comparison passed",name)


def product_of_powers(args,exp):
    value=Q(1)
    for x,e in zip(args,exp):
        value*=x**e
    return value


if __name__=="__main__":
    rejects(v.matrix,[[1,2],[2,1]],2,True)
    rejects(v.matrix,[[1,0],[1,1]],2,True)
    rejects(v.cover,"UU",{(1,):1},1,(1,),Q(0),Q(0))
    rejects(v.cover,"UU",{(1,):0},1,(1,),Q(0),Q(0))
    rejects(v.bern,{(0,):1<<61},1,(0,),1,Q(0),Q(0))
    print("indefinite, asymmetric, sign-changing, zero and overflow tests rejected")
    direct(v.read_blocks(v.load()))
