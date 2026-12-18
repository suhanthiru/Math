"""One vertex of weight >1 in a regular graph of order 45.
Generate every signed multiset of petals, with an independent multiset of
alternating even cycles. Check the determinant obstruction over the integers.
"""
from collections import Counter
from math import isqrt

# A path on m vertices with diagonal 45 and edge entries of absolute value 4.
D=[1,45]
for j in range(2,45):D.append(45*D[-1]-16*D[-2])
def contribution(m,sigma=1):
    # Twice the end cofactors, including the closing edges. The first edge
    # has sign sigma, the last sign (-1)^m sigma.
    endpoints=(-4)**(m-1) * (-1)**(m*(m+1)//2)*sigma**(m+1)
    return 32*(D[m-1]+endpoints)

def moments():
    types=[]
    cycles=[]
    for m in range(2,45):
        if m%2:
            t=contribution(m)
            cycles.append((m+1,45*D[m]-t))
            types.append((m,0,t))
        else:
            for s in (-1,1):types.append((m,s,contribution(m,s)))
    return types,cycles

def compute():
    types,cycles=moments()
    count=Counter();num=0
    def wheel(i,size,value):
        nonlocal num
        v=value*45**(size%2)
        if v>=0 and isqrt(v)**2==v:raise ArithmeticError(('unresolved square',size,v))
        count[size]+=1
        num+=1
        for j in range(i,len(cycles)):
            n,d=cycles[j]
            if size+n>45:break
            wheel(j,size+n,value*d)
    def visit(i,n,petals,balance,prod,det):
        if petals>=2 and balance==0:wheel(0,n,det)
        for j in range(i,len(types)):
            m,delta,c=types[j]
            if n+m>45:break
            visit(j,n+m,petals+1,balance+delta,prod*D[m],det*D[m]-prod*c)
    visit(0,1,0,0,1,45)
    for n in sorted(count):print(n,count[n])
    if num!=487904:raise ValueError('unexpected enumeration size')
    print('VERIFIED',num,'one-heavy descriptions')
if __name__=='__main__':compute()
