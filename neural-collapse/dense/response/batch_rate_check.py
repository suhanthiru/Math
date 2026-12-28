"""Exact scalar exercises for §§137 and 138. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import csv
OUT=Path(__file__).resolve().parent/'logs'
ZERO=Q(0);ONE=Q(1)
def write(name,records):
    with (OUT/(name+'.csv')).open('w',encoding='utf8',newline='') as f:
        dst=csv.DictWriter(f,list(records[0]));dst.writeheader();dst.writerows(records)
def ratios(b,t,g,m,s,c,cyclic=False):
    assert len(m)==len(s)==len(g) and all(r>=0 for r in s)
    for i in range(0 if cyclic else 1,len(s)):
        assert s[i]**2==t*s[i-1]**2+(1-t)*g[i]**2
        assert m[i]==b*m[i-1]+(1-b)*g[i]
        u=(1-b)*(g[i]/c-1)
        assert (b*b-t)*s[i-1]**2+2*b*u*s[i-1]+u*u-(1-t)*g[i]**2==0
        assert any((b*b-t,2*b*u,u*u-(1-t)*g[i]**2)) or b==t==0
    assert all(p==c*(1+v) for p,v in zip(m,s))
def exact_examples():
    test=[]
    def emit(panel,b,t,g,m,s,c,cyclic=False):
        ratios(b,t,g,m,s,c,cyclic)
        test.append(dict(example=panel,beta=b,tau=t,
           force=' '.join(map(str,g)),first=' '.join(map(str,m)),root=' '.join(map(str,s)),response=c))
    pairs=[(Q(28,83),Q(13,112),[Q(4),ONE],[Q(120,37),Q(65,37)],[Q(19,5),Q(8,5)],Q(25,37)),
           (Q(9,10),ZERO,[Q(1,9),ZERO],[Q(10,171),Q(1,19)],[Q(1,9),ZERO],Q(1,19))]
    for b,t,g,m,s,c in pairs:
        emit('periodic',b,t,g,m,s,c,True)
        radius=(m[1]-m[0])/(m[0]*s[1]-m[1]*s[0])
        assert radius==1
        for r in (Q(1,4),Q(3,4),Q(5,4),Q(2)):
            assert (r*m[0])/(1+r*s[0])!=(r*m[1])/(1+r*s[1])
    # Three equal ratios permit a continuum of positive force scales.
    # The first displayed state has already processed its own observation.
    for k in range(1,13):
        b=Q(9,10);t=Q(1,4);z=Q(k)
        w=2*(z-Q(3,4)/z);s2=(z+Q(3,4)/z)/2
        assert s2*s2==w*w/16+Q(3,4)
        r=1/(4*w);c=1/(4*w+(s2-b*w/2)/(1-b))
        s=[r*w,r*w/2,r*s2];m=[c*(1+x) for x in s]
        emit('three',b,t,[None,ZERO,r],m,s,c)
    # An isolated scale with two zero insertions in a four-state block.
    b=Q(9,10);t=Q(9,16);c=Q(5,19);r=Q(5,6)
    s=[Q(2,3),Q(1,2)]*2;m=[c*(1+x) for x in s]
    emit('four',b,t,[None,ZERO,r,ZERO],m,s,c)
    write('batch_scalar',test);return len(test)

def poly(A):
    if len(A)==1:return A[0]
    if len(A)==2:return A[0]-A[1]
    a,b,c=A[:3]
    if len(A)==3:return (a+b-c)**2-4*a*b
    a,b,c,d=A
    return ((a+b-c-d)**2-4*a*b-4*c*d)**2-64*a*b*c*d

def check_shapes():
    records=[]
    for h in [Q(1,4),Q(1,2),Q(3,4),Q(9,10)]:
        t=h*h
        for b in sorted({ZERO,h,t,Q(1,2),Q(9,10),Q(99,100)}):
            totals=dict(beta=b,tau=t,constant=0,zero_impossible=0,polynomial=0,four_terms=0,one_middle=0)
            for g in product(map(Q,range(-2,3)),repeat=3):
                if len(set(g))==1:
                    totals['constant']+=1;continue
                if 0 in g and (b<=h or (g[0]==g[1]==0 or g[1]==g[2]==0)):
                    totals['zero_impossible']+=1;continue
                if g[0]==0 and g[2]==0:totals['one_middle']+=1
                l=(g[1]-g[2],g[2]-g[0],g[0]-g[1])
                assert sum(l)==0 and sum(x*y for x,y in zip(l,g))==0 and any(l)
                co=[-b*l[0],l[0]-b*l[1],l[1]-b*l[2],l[2]]
                d=ZERO;group={ZERO:co[0]}
                for j in range(1,4):
                    d+=(1-t)*g[j-1]**2/t**j
                    group[d]=group.get(d,ZERO)+h**j*co[j]
                keep=[(v,x) for x,v in group.items() if v]
                assert keep,(b,t,g,group)
                if len(keep)==4:totals['four_terms']+=1
                assert any(poly([v*v*(x+k) for v,x in keep]) for k in range(5)),(b,t,g)
                totals['polynomial']+=1
            assert sum(totals[k] for k in ['constant','zero_impossible','polynomial'])==125
            records.append(totals)
    write('batch_shapes',records)
    return {k:sum(v[k] for v in records) for k in list(records[0])[2:]}
if __name__=='__main__':print(exact_examples(),check_shapes())
