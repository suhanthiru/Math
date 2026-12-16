"""Check physical moves and all deletion bounds for Propositions 9 and 9a.

Independent of the 275 proof files. Row bounds are exactly the inequalities
specified in the note. This checks containment, disjointness and the earliest
changed agent. The derivations of the bounds themselves are on paper.
"""
from itertools import combinations,permutations
from collections import Counter

S,A,B,P=range(4)
N=tuple(range(4))
Z,F=1,512
counts=Counter()

def require(test,msg):
    if not test: raise ValueError(msg)

def bits(mask):
    return tuple(1<<g for g in range(10) if mask & (1<<g))

def pairs(mask):
    return tuple(g+h for g,h in combinations(bits(mask),2))

def drops(mask):
    return tuple(mask-g for g in bits(mask))

def pieces(mask):
    return tuple(sum(w) for k in range(2,mask.bit_count()) for w in combinations(bits(mask),k))

def fits(b,upper):
    return any(b & u == b for u in upper)

def audit(label,x,y,ceilings,improve,condition):
    require(sum(y)==(y[0]|y[1]|y[2]|y[3]) and sum(y)<1024,(label,'physical overlap',y))
    require(all(y[i]!=x[i] for i in improve),(label,'unchanged gain'))
    for i in N:
        for j in N:
            if i==j:continue
            for d in drops(y[j]):
                require(fits(d,ceilings[i]),(label,'missing bound',x,y,i,j,d))
                counts['deletions']+=1
    for order in permutations(N):
        if not condition(order):continue
        first=next(j for j in order if y[j]!=x[j])
        require(first in improve,(label,'priority',x,y,order))
        counts['orders']+=1
    counts['moves']+=1

def run(na,nb,np,k):
    # Labels can be permuted inside a bundle. The one good retained at
    # a is 2. The k goods retained at b are the first k in its block.
    xa=2*((1<<na)-1)
    xb=(1<<(na+1))*((1<<nb)-1)
    xp=511-xa-xb-Z
    r=2
    qa=xa-r
    rb=sum(bits(xb)[:k])
    pa=r+F
    e=qa+xb
    d=qa+rb
    require(xp.bit_count()==np and 0<k<nb and qa.bit_count()<=2 and k<=2,'shape')
    x=(Z,xa,xb,xp)
    # Bounds at old utilities. X_a and X_b are unenvied. D is low for s.
    # Old deletions and f also cover every singleton except z.
    old=[F,xa,xb,*[m for b in x for m in drops(b)]]
    s=[*old,d]
    b=[*old,Z]
    ep=pairs(e)
    # In a's row the best E pair covers Q_a and R_b, hence f and r.
    require(fits(qa,ep) and fits(rb,ep),'best pair cannot be used')
    at=[*ep,F,r]
    at_g=[*at,*drops(xp)]
    pt=[*ep,*bits(xp),r,F]
    def earlier(order):return min(order.index(S),order.index(B))<order.index(A)
    def either(order):return order[0] in (S,B)
    def b_first(order):return order.index(B)<min(order.index(A),order.index(P))
    def all_orders(order):return True
    for best in ep:
        audit('G not above best E pair',x,(pa,best,Z,xp),(s,at_g,b,old),{S,B},earlier)
    audit('all deletions tolerated in D',x,(pa,d,Z,xp),(s,old,b+list(drops(d)),old+list(drops(d))),
          {S,A,B},all_orders)
    for g in drops(xp):
        for c in ep:
            audit('p gains a pair',x,(pa,g,Z,c),(s,at_g,b,old),{S,B,P},earlier)
            audit('C covers the others',x,(pa,g,Z,c),(s,at_g,b,pt),{S,B},either)
        for y in pieces(d):
            audit('p gains from D',x,(pa,g,Z,y),(s,at_g,b+list(drops(d)),old),{S,B,P},earlier)
    for w in bits(xp):
        for best in ep:
            audit('W covers the others',x,(pa,best,Z,w),(s,at,b,pt),{S,B},either)
    for h in pieces(d):
        if not (h&qa and h&rb):continue
        audit('z beats G for a',x,(pa,Z,h,xp),(s,at_g,b,old+list(ep)),{S,B},earlier)
        for g in drops(xp):
            audit('z beats t for p',x,(pa,g,h,Z),(s,at_g,b,pt),{S,B},either)
            for t in bits(pa):
                audit('b gains with s unchanged',x,(Z,g,h,t),(s,at_g,b,pt),{B},b_first)

def main():
    rows=[]
    for na in (2,3):
        for np in (2,3):
            nb=8-na-np
            for k in range(1,min(nb,3)):
                run(na,nb,np,k)
                if not (na==2 and k==1):
                    rows.append(f'T1{na}{nb}{np}s01{k}x')
    require(len(rows)==5,'unexpected inventory')
    print('Five residual patterns',sorted(rows))
    print('PASS. All moves from the five patterns and two simpler patterns.',dict(counts))

if __name__=='__main__':
    main()
