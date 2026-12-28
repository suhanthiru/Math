"""Exact test of an incomplete offer with no common three-choice partition."""
from itertools import combinations

BASE=(
 (9000,1160,80,310,320,1,6,2,5000,5000,9004,1),
 (100,50,330,160,170,5750,1,4500,5000,5000,9800,1),
 (6200,2200,1500,1000,1000,4650,20,4200,23,27,10000,1))
Q=1023
J=3072

def check(condition,why):
    if not condition:raise ValueError(why)

def bits(x):
    while x:
        yield x&-x
        x &= x-1

def subs(x):
    y=x
    while True:
        yield y
        if not y:return
        y=(y-1)&x

def run():
    pay=[]; demand=[]
    for row in BASE:
        v=[0]*4096
        for m in range(1,4096):
            x=m&-m
            v[m]=v[m-x]+4096*row[x.bit_length()-1]+x
        check(len(set(v))==4096 and min(v[1:])>0,'genericity')
        pay.append(v)
        demand.append([max((v[m-x] for x in bits(m)),default=0) for m in range(4096)])
    def accepted(i,Y,slots):
        return pay[i][Y]>=demand[i][J] and all(pay[i][Y]>=demand[i][x] for x in slots)
    # No requirement that the third payment fill all remaining goods.
    seen=set()
    for a in subs(Q):
        if not accepted(0,a,()):continue
        for c in subs(Q-a):
            if not accepted(1,c,(a,)) or not accepted(0,a,(c,)):continue
            for f in subs(Q-a-c):
                if accepted(2,f,(a,c)) and accepted(0,a,(f,)) and accepted(1,c,(f,)):
                    seen.add((a,c,f))
    check(seen=={(65,768,62)},'witnesses')
    old=next(iter(seen))
    check(sum(old)==Q-128,'spare')
    envy=[(i,j) for i in range(3) for j in range(3) if pay[i][old[j]]>pay[i][old[i]]]
    check(envy==[(0,1)],'unique envy')
    print('Generic rows. All witnesses',sorted(seen),'envy',envy,'spare',Q-sum(old))
    print('Own payment and threshold',[(p[x],d[J]) for p,x,d in zip(pay,old,demand)])
    for i in range(3):
        check(max(pay[i][x] for x in bits(Q))<demand[i][J],'singleton')
    twins=[]; possible=[]
    for i in range(3):
        safe=set(); pairs=0
        for a in subs(Q):
            if not accepted(i,a,()):continue
            for c in subs(Q-a):
                if c<=a or not accepted(i,c,(a,)) or not accepted(i,a,(c,)):continue
                pairs+=1
                r=Q-a-c
                if accepted(i,a,(r,)) and accepted(i,c,(r,)):
                    safe.add(tuple(sorted((a,c,r))))
        twins.append(safe); possible.append(pairs)
    check(possible==[140,196,16],'pair totals')
    check(list(map(len,twins))==possible,'partition totals')
    check([sum(0 not in t for t in r) for r in twins]==[138,190,14],'nonempty totals')
    check(all(not x&y for x,y in combinations(twins,2)),'two rows have two options')
    print('Reciprocal pairs',possible,'partitions with two choices',list(map(len,twins)))
    print('PASS. Pairwise intersections empty, even allowing empty parts.')

if __name__=='__main__':run()
