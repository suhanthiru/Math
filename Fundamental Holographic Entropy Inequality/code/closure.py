"""Necessary constraints for all fractional or integral contractions.
The full-domain fractional formulation suffices when testing validity."""
from encode import terms,pins
from stars import hipvec
from lift import lv
import itertools as it
from pathlib import Path
import time,sys,json
import numpy as np

def enc(row,side):
    m=0
    for b,(_,a) in zip(row,side):
        assert b==0 or b==a
        m=(m<<a)+((1<<b)-1)
    return m
def dec(m,side):
    out=[]
    for _,a in reversed(side):
        out.append((m&((1<<a)-1)).bit_count())
        m>>=a
    return out[::-1]
def closure(v,limit=800):
    n,L,R=terms(v)
    P=list(dict.fromkeys((enc(x,L),enc(y,R)) for x,y in zip(pins(n,L),pins(n,R))))
    found=set(P)
    A=[]
    parents=[None]*len(P)
    i=0
    def med(a,b,c):return (a&b)|(b&c)|(a&c)
    while i<len(P) and len(P)<=limit:
        x,y=P[i]
        ti=0
        for j in range(i):
            a,b=P[j]
            slack=(x^a).bit_count()-(y^b).bit_count()
            if slack<0:return False,(i,j,slack,P,parents)
            if not slack:
                ti|=1<<j
                common=ti&A[j]
                while common:
                    k=(common&-common).bit_length()-1;common&=common-1
                    c,d=P[k];p=(med(x,a,c),med(y,b,d))
                    if p not in found:
                        P.append(p)
                        found.add(p)
                        parents.append((i,j,k))
        A.append(ti);i+=1
    return (True if i==len(P) else None),(len(P),P,parents)

def show(v,rc):
    p,z=rc
    print(p,z[0] if p is not False else z[:3],end=' ')
    if p is False:
        i,j,s,P,f=z
        def q(i):return 'ABCDEFGHIO'[:len(v).bit_length()] [i] if i<len(v).bit_length() else ('O' if f[i] is None else '('+''.join(q(k) for k in f[i])+')')
        print(q(i),q(j),end=' ')
    print(flush=True)

if __name__=='__main__':
    v=hipvec('F7')
    show(v,closure(v))
    for p in sys.argv[1:]:
        print(p)
        for i,c in enumerate(json.load(open(p))):
            w=lv(v,c[:20],c[20:])
            print(i,end=' ');show(w,closure(w))
