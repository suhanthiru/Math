"""Alternating cycle exchanges and shorter inventories for the ten-good proof.

The direct argument is in Lemmas 17 and 17a. No SAT solver or optimization library
is needed here. Option --verify replays the 80 files used after Lemmas 17 and 17a
and Proposition 8. With --paired it checks the 68-file variant.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
import argparse, sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import N, ITEMS, ALL, Instance, need
from circuits import roots,name,lives
from paired_first import NINE

S,A,T,B=N

def patterns():
    return {name(c):c for c in roots() if lives(c) and len(c[0])==4
            and c[0][0]==(1,0) and c[0][2]==(2,0)
            and c[0][1][1]>0 and c[0][3][1]>0}

def exclusions():
    pats=patterns()
    need(len(pats)==10,'wrong number of alternating cases with a pair at t')
    last_one={k for k in pats if k.endswith('01')}
    short={k for k in pats if k[7]=='1'}
    need(len(last_one)==6 and len(short)==6,'wrong retained counts')
    # If the only two agents sharing a favorite are first, s,B are
    # those two, so t cannot be first. This removes every r_A=1 case.
    both=last_one|{'T3312s11xx'}
    paired=short|both|NINE
    return both,paired

def possible(c,order):
    # All indices in the order refer to S,A,T,B before relabelling.
    ra,rb=(c[0][i][1] for i in (A,B))
    s,a,t,b=(order.index(u) for u in N)
    return s<b<a and t<a and rb>1 and (ra>1 or t==0)

def exchange(inst,x,roles,ra,rb):
    # x and the rows already use priority order. roles maps the four
    # named vertices s,A,t,B into that order.
    s,a,t,b=roles
    f=ALL-sum(x)
    need(x[s].bit_count()==1 and x[t].bit_count()==2 and f.bit_count()==1,'shape')
    old=inst.value(x)
    pa,pb=ra+f,rb+f
    later=max(a,b)
    earlier=min(a,b)
    u=inst.v
    g=max(ITEMS[x[t]],key=u[later].__getitem__)
    h=x[t]-g
    y=list(x)
    if b<s:
        # B shifts to s. Each of X_A, X_t, X_B and P_B can be
        # released to s by a path containing that strict improvement.
        chosen=max((x[a],x[t],x[b],pb),key=u[s].__getitem__)
        y[b],y[s]=x[s],chosen
        if chosen in (x[a],x[t]):y[t]=pb
        if chosen==x[a]:y[a]=x[t]
        why='path to s'
    elif a<t:
        # A shifts to t. X_B covers both deletions of X_t for t.
        chosen=max((x[a],x[b],pa),key=u[t].__getitem__)
        y[a],y[t]=x[t],chosen
        if chosen==x[b]:y[s],y[b]=pa,x[s]
        why='path to t'
    elif t!=0 and inst.trim[t][pa]<=u[t][rb]:
        y[s],y[a],y[t],y[b]=pa,x[t],rb,x[s]
        why='let t lose'
    elif t<later:
        if u[later][g]<=max(u[later][x[earlier]],u[later][pa if later==a else pb]):
            # The obstruction from Lemma 5 is missing, so apply its path.
            y=inst.two_sources(x,roles,{a:(s,f,ra),b:(t,f,rb),s:(b,0,x[s]),t:(a,0,x[t])})
            why='two sources'
        elif later==b:
            y[t],y[b]=pb,g
            why='let B lose'
        elif rb.bit_count()==1:
            y[s],y[a],y[t],y[b]=pa,g,rb+h,x[s]
            why='let A lose'
        else:
            return None
    else:
        return None
    need(all(not y[i]&y[j] for i in N for j in range(i)),'overlap')
    need(inst.accepts(y) and inst.value(y)>old,('invalid exchange',x,y,roles,why))
    return y,why

def tests():
    from exercise import profile
    both,paired=exclusions()
    reason=Counter()
    patterns_count=Counter()
    for k,c in patterns().items():
        count=0
        for order in permutations(N):
            if possible(c,order):count+=1
            roles=tuple(order.index(i) for i in N)
            s,a,t,b=roles
            # Work first with the typical missing obstruction, then
            # impose an obstructing good in each possible physical position.
            for which in (-1,0,1):
                raw,x=profile(c,order,include_early=True)
                if which!=-1:
                    i=max(a,b)
                    g,h=[v.bit_length()-1 for v in ITEMS[x[t]]]
                    if which:g,h=h,g
                    raw[i][g]=1170
                    raw[i][h]=150 if i==a else 20
                inst=Instance(raw)
                need(inst.accepts(x) and inst.improve_path(x) is None,'construction')
                inc=inst.incoming(x)
                def part(j,i):
                    return next(r for q,f,r in inc[j] if q==i and f!=0)
                ra,rb=part(a,s),part(b,t)
                ans=exchange(inst,x,roles,ra,rb)
                if not possible(c,order):need(ans is not None,(k,order))
                if ans:reason[ans[1]]+=1
        patterns_count[count]+=1
        if k in both:need(count==0,k)
        if k in paired:
            need(all(not possible(c,order) for order in permutations(N)
                     if set(order[:2])=={S,B}),k)
    need(patterns_count=={0:6,1:3,3:1},patterns_count)
    need(len(reason)==6,reason)
    print('Surviving priority orders per case',dict(sorted(patterns_count.items())))
    print('Ten patterns, 24 orders and three tests per order.',dict(reason))
    for c in roots():
        if lives(c) and name(c).endswith('s11xx'):
            need(name(c)=='T3312s11xx','other mutual single claim')
    print('Seven cases removed for all priorities',sorted(both))
    print('Nineteen removed when the unique repeated pair goes first',sorted(paired))

def verify(folder,paired):
    import pure
    missing=exclusions()[int(paired)]
    need(missing<pure.cases,'unknown omitted case')
    count=Counter()
    keys=sorted(pure.cases-missing)
    for key in keys:
        code,record,_=pure.check_file(folder/(key+'.json.gz'))
        need(code==key,'mislabelled proof')
        count.update(record)
    print('PASS. Shorter inventory',len(keys),'cases,',sum(count.values()),'records.',dict(count))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verify',action='store_true')
    p.add_argument('--paired',action='store_true')
    p.add_argument('--directory',type=Path,default=HERE/'certified')
    a=p.parse_args()
    if a.verify:verify(a.directory,a.paired)
    else:tests()
