"""Link possibilities on an ordered cyclic reference. Slots can repeat."""
from itertools import product
from functools import cache
import collections
from operator import or_
from functools import reduce
V=range(3)
def bit(i,j):return 1<<(3*(i%3)+j)
def group(i):return sum(bit(i,j) for j in V)
def early(i,t):return sum(bit(i,j) for j in range(t))
def late(i,t):return group(i)^early(i,t)
def N(i,t,j,s):
    if i==j:
        a,b=sorted((t,s))
        return late(i+1,a)|early(i,b),group(i+2)|(late(i+1,a)^late(i+1,b))
    if (i+1)%3!=j:return N(j,s,i,t)
    return (group(i)|late(i+1,max(t,s))|early(i+2,s),)
def P(i,j):
    if i==j:return (group(i+1),group(i+2))
    if (i+1)%3!=j:return P(j,i)
    return (group(i+1)|group(i+2),group(i+1)|group(i))
def M(i,t,j):
    if j==i:return N(i,t,i,0)
    if j==(i+1)%3:return N(i,t,i,3)
    return group(i)|group(i+2),group(i+2)|late(i,t)|early(i+1,t)
def names(m):
    return ''.join(str(i)+'/' for i in range(9) if (m>>i)&1)
def test():
    for j in V:
        for u in P(0,j):
            stats=[sum(not (u&a&b) for a in M(i,1,0) for b in M(i,1,j)) for i in V]
            print('pure',j,names(u),stats,sum(z>0 for z in stats))
    for s in (1,2):
        for j in V:
            for u in N(0,1,j,s):
                stats=[sum(not(u&a&b) for a in M(0,1,i) for b in M(j,s,i)) for i in V]
                print('split',j,s,names(u),stats,sum(z>0 for z in stats))
if __name__=='__main__':test()
