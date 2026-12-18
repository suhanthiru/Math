"""The 11-case construction for four agents with a 2,1,1 choice of favorites.

Supply a JSON profile, use --test for exchange controls, or --verify to
check the finite part. The exchange arguments are in Theorem 20 and its off-cycle extension.
No discovery code and no external libraries are needed.
"""
import argparse, sys, json
from fractions import Fraction
from pathlib import Path
from collections import Counter
from itertools import permutations

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import N, ALL, DEFAULT, ITEMS, Instance, subsets, need, parse, lift, row_tables, verify_original
from circuits import roots, name, lives, norm
from paired_first import assigned
from four_exchange import exchange

MUTUAL='T3312s11xx'
def family(k):
    if k==MUTUAL:return 'mutual'
    if k[1]!='1':return 'bank'
    tags=''.join('1' if c in '123' else c for c in k[6:])
    return {'011x':'triangle','0011':'old twice','0110':'consecutive',
            '0111':'three claims','0101':'alternating'}[tags]

def inventory():
    sets={name(c):family(name(c)) for c in roots() if lives(c)}
    need(Counter(sets.values())==Counter({'bank':26,'mutual':1,'triangle':9,
          'old twice':9,'consecutive':9,'three claims':18,'alternating':15}),sets)
    return sets

def signature(x,cycle,arrows):
    marks=tuple((x[j].bit_count(),arrows[j][2].bit_count() if arrows[j][1] else 0) for j in cycle)
    return name(norm(marks,[x[i].bit_count() for i in N if i not in cycle]))

def best(u,*options):return max(options,key=u.__getitem__)
def pair_menu(m):return [h for h in subsets(m) if h.bit_count()==2]
def trim(u,m):return best(u,*(m-g for g in ITEMS[m]))
def top(u,m,k):return sum(sorted(ITEMS[m],key=u.__getitem__,reverse=True)[:k])
def first_hit(U,limits):
    for mask in sorted(subsets(U),key=int.bit_count):
        for i,(u,floor) in enumerate(limits):
            if u[mask]>u[floor]:return mask,i
    raise AssertionError('no minimal violator')

def physical(order,y):
    return [y[order.index(i)] for i in N]

class Short(Instance):
    def lookup(self,x,cycle,arrows):
        return self.dispatch(x,cycle,arrows)

    def dispatch(self,x,cycle,arrows,extra=None):
        k=signature(x,cycle,arrows)
        t=family(k)
        if t=='bank' and extra is None:
            return super().lookup(x,cycle,arrows)
        if t=='mutual' and extra is None:
            return self.mutual(x,cycle,arrows)
        if extra is None:
            s=next(i for i in cycle if x[i].bit_count()==1)
            j=cycle.index(s)
            c=cycle[j:]+cycle[:j]
        else:
            s,b=extra
            j=cycle.index(b)+1
            c=(s,)+cycle[j:]+cycle[:j]
            fake={**arrows,s:(b,0,x[s])}
            t=family(signature(x,c,fake))
        f=ALL-sum(x)
        if t=='triangle':
            s,a,b=c
            p=next(i for i in N if i not in c)
            need(max(s,b)<min(a,p),'priority')
            o=(s,a,b,p)
            line,y=exchange(tuple(x[i] for i in o),tuple(self.v[i] for i in o),
                          arrows[a][2],arrows[b][2],f)
            return physical(o,y),'triangle '+str(line)
        s,a,p,b=c if t!='old twice' else (s,c[2],c[1],c[3])
        need(max(s,b)<min(a,p),'priority')
        order=(s,a,p,b)
        z,A,P,B=(x[i] for i in order)
        S,V,W,Z=(self.v[i] for i in order)
        ra=arrows[a][2]
        rb=arrows[b][2]
        pa=ra+f
        qa=A-ra
        G=trim(V,P)
        h=P-G
        def out(sa,aa,pp,bb,why):
            if extra is not None and sa==(P if t=='old twice' else pa):
                need(bb==z,'missing singleton')
                sa,bb=bb,sa
            return physical(order,(sa,aa,pp,bb)),why
        def shorter(e,u,v):
            if extra is not None and e==(s,a,b):e=(b,a)
            # u can make a minimum claim on v. Use u's old favorites there.
            sub={vtx:arrows[vtx] for vtx in e}
            part=top(self.v[u],x[v],arrows[v][2].bit_count())
            sub[v]=(u,f,part)
            y=self.rotation(x,e,sub)
            if y is not None:return y,'substitution in shorter cycle'
            y,what=self.lookup(x,e,sub)
            return y,'shorter '+what

        if t in ('old twice','alternating') and V[G]<=max(V[B],V[pa]):
            return self.two_sources(x,cycle,arrows),'two sources'
        if t=='old twice':
            H,i=first_hit(qa+rb,[(V,G),(S,z),(Z,B)])
            return out(*[(P,H,pa,z),(H,G,pa,z),(z,G,pa,H)][i],'old '+str(i))
        def choice(J,U,L):
            H,i=first_hit(U,[(W,L),(S,z),(Z,B)])
            return out(*[(pa,J,H,z),(H,J,L,z),(z,J,L,H)][i],'choice '+str(i))
        L=trim(W,pa)
        if t in ('consecutive','three claims'):
            rp=arrows[p][2]
            qp=P-rp
            D=qa+rp
            menu=[qa,rp,*pair_menu(D)]
            if t=='consecutive':
                J=best(V,*menu,B,P)
                return out(pa,J,P if J==B else B,z,'old end')
            if V[rb+f]>V[A]:return shorter((s,a,b),a,b)
            if any(W[e+f]>W[P] for e in ITEMS[A]):return shorter((a,p),p,a)
            E=qp+rb
            if E.bit_count()==2:
                return out(pa,best(V,*menu),E,z,'second pair')
            if D.bit_count()==2:
                if W[rb]>=W[L]:return out(pa,D,rb,z,'first pair')
                return choice(D,E,L)
            return out(pa,best(V,qa,rp),best(W,qp,rb),z,'two triples')
        # Alternating cycle. Any shorter triangle has already been proved.
        if V[rb+f]>V[A]:return shorter((s,a,b),a,b)
        if P.bit_count()==2:
            if ra.bit_count()==1:
                return out(pa,P,rb,z,'alternating first')
            if rb.bit_count()==1:
                if p<a:return out(pa,G,rb+h,z,'alternating later source')
                parcel=best(W,A,pa,B)
                if parcel==B:return out(pa,P,B,z,'alternating path long')
                return out(z,P,parcel,B,'alternating path short')
            if W[B]>=W[L]:return out(pa,P,B,z,'pair to a')
            if V[h]>=V[qa]:return choice(P,B+qa,L)
            return choice(G+qa,rb+h,L)
        if ra.bit_count()>1:
            if W[h]>=W[f]:return out(pa,G,rb+h,z,'two new pairs')
            e=next(g for g in ITEMS[G] if any(self.v[i][g+f]>self.v[i][x[i]] for i in (s,a,b)))
            if S[e+f]>S[z]:return out(e+f,A,best(W,B,P-e),z,'spare to s')
            if Z[e+f]>Z[B]:return out(z,A,best(W,B,P-e),e+f,'spare to b')
            if W[rb]>=W[L]:return out(pa,e+qa,rb,z,'spare to s and a pair')
            return choice(e+qa,rb+(P-e),L)
        if P.bit_count()==3 and W[B]>=W[f]:
            return out(pa,G,B,z,'triple to pair')
        if P.bit_count()==4 and W[B]>=self.trim[p][P]:
            return out(pa,P,B,z,'quadruple')
        H,i=None,None
        for T in sorted(subsets(P),key=int.bit_count):
            if T.bit_count()>P.bit_count()-2:break
            for observer in (s,b,a):
                if self.v[observer][T+f]>self.v[observer][x[observer]]:
                    H,i=T,observer
                    break
            if H:break
        need(H is not None,'no wanted replacement')
        if H.bit_count()==1:
            parcel=best(W,B,P-H)
            if i==a:return out(pa,best(V,H,qa),parcel,z,'a wants one')
            J=A
            if A.bit_count()==3:
                J=best(V,*pair_menu(A))
                g=best(V,*ITEMS[P])
                if V[g]>V[J]:return out(pa,g,P-g,z,'favorite outside')
        else:
            parcel=rb+best(W,*ITEMS[P-H])
            J=A
            if i==a:return out(pa,best(V,H,qa),parcel,z,'a wants two')
        if i==s:return out(H+f,J,parcel,z,'s wants '+str(H.bit_count()))
        return out(z,J,parcel,H+f,'b wants '+str(H.bit_count()))

    def mutual(self,x,cycle,arrows):
        # Proposition 8, two triple sources each retaining one good.
        i,j=max(cycle),min(cycle)
        s,p=sorted((k for k in N if k not in cycle),key=lambda k:x[k].bit_count())
        f=ALL-sum(x)
        D={i:x[i]-arrows[i][2]+arrows[j][2],j:x[j]-arrows[j][2]+arrows[i][2]}
        def out(yi,yj,ys,yp,why):
            return physical((i,j,s,p),(yi,yj,ys,yp)),'mutual '+why
        def block(d):
            return next(((k,m) for k in (s,p) for m in pair_menu(D[d])
                        if self.v[k][m]>self.v[k][x[k]]),None)
        pi,pj=arrows[i][2]+f,arrows[j][2]+f
        hi,hj=block(i),block(j)
        if not hi:return out(D[i],pi,x[s],x[p],'no block i')
        if not hj:return out(pj,D[j],x[s],x[p],'no block j')
        B=best(self.v[i],*pair_menu(D[i]))
        g=best(self.v[i],*ITEMS[x[p]])
        if self.v[i][g]<=self.v[i][B]:return out(B,pi,x[s],x[p],'best pair')
        k,H=hi
        h=D[i]-H
        if k==p:return out(g+h,pi,x[s],H,'pair blocker')
        if self.v[i][x[s]]>self.v[i][x[i]]:return out(x[s],pi,H,x[p],'source i')
        if self.v[p][x[s]]>self.v[p][x[p]]:return out(g+h,pi,H,x[s],'outsider')
        return out(g+h,x[s],H,hj[1],'source j')


class Eleven(Short):
    """The off-cycle extension. Only the eleven nonsingleton cases use files."""
    def lookup(self,x,cycle,arrows):
        if all(r.bit_count()>=2 for r in x):
            return Instance.lookup(self,x,cycle,arrows)
        s=next(i for i in N if x[i].bit_count()==1)
        b=next(i for i in N if self.v[i][x[s]]>self.v[i][x[i]])
        need({s,b}=={0,1},'shared first choices required')
        if s in cycle:return self.dispatch(x,cycle,arrows)
        if len(cycle)==3:return self.dispatch(x,cycle,arrows,(s,b))
        if b in cycle:
            a=next(k for k in cycle if k!=b)
            p=next(k for k in N if k not in (s,a,b))
            return self.inside(x,s,a,b,p,arrows)
        return self.outside(x,s,b,cycle,arrows)

    def inside(self,x,s,a,b,p,arrows):
        order=(s,a,b,p)
        z,A,B,P=(x[k] for k in order)
        S,V,Z,W=(self.v[k] for k in order)
        f=ALL-sum(x)
        ra,rb=arrows[a][2],arrows[b][2]
        pa=ra+f
        D,E=A-ra+rb,A-ra+B
        options=[q for q in subsets(E) if
                 all(self.trim[i][q]<=self.v[i][x[i]] for i in (s,b,p))]
        U=best(V,*options)
        C=best(W,*options)
        need(V[U]>=self.trim[a][pa],'threshold')
        t=trim(W,pa)
        Y=best(W,*(q for q in subsets(P) if self.trim[a][q]<=V[U]))
        if W[Y]>=max(W[t],self.trim[p][U]):
            return physical(order,(z,U,pa,Y)),'inside 1'
        G=min((q for q in subsets(P) if V[q]>V[U]),key=int.bit_count)
        if W[C]>=W[t]:return physical(order,(z,G,pa,C)),'inside 2'
        H,i=first_hit(D,[(S,z),(Z,B),(W,P)])
        need(i!=2,'impossible blocker')
        return physical(order,(H,G,z,t) if i==0 else (z,G,H,t)),'inside '+str(i+3)

    def outside(self,x,s,b,cycle,arrows):
        f=ALL-sum(x)
        # When b is also a source, the required incoming arrow is a
        # minimum claim, not an old envy edge. b holds a pair.
        i,parcel=next((k,Y) for Y in (x[b],*(g+f for g in ITEMS[x[b]]))
                      for k in cycle if self.v[k][Y]>self.v[k][x[k]])
        j=next(k for k in cycle if k!=i)
        D={i:x[i]-arrows[i][2]+arrows[j][2],j:x[j]-arrows[j][2]+arrows[i][2]}
        def block(d):
            return next(((k,m) for k in (s,b) for m in pair_menu(D[d])
                        if self.v[k][m]>self.v[k][x[k]]),None)
        hi,hj=block(i),block(j)
        order=(s,i,j,b)
        if not hi:return physical(order,(x[s],D[i],arrows[i][2]+f,x[b])),'outside i'
        if not hj:return physical(order,(x[s],arrows[j][2]+f,D[j],x[b])),'outside j'
        J=best(self.v[j],*pair_menu(D[j]))
        g=best(self.v[j],*ITEMS[x[b]])
        if self.v[j][g]>self.v[j][J]:
            k,H=hj
            h=D[j]-H
            if k==b:return physical(order,(x[s],arrows[j][2]+f,g+h,H)),'outside high b'
            return physical(order,(H,arrows[j][2]+f,g+h,x[s])),'outside high s'
        k,H=hi
        return physical(order,(H,parcel,J,x[s]) if k==s else (x[s],parcel,J,H)),'outside blocked'

def construct(rows,folder=DEFAULT,trace=None,classic=False):
    raw=parse(rows)
    order,tops=assigned(raw)
    ranked=[raw[i] for i in order]
    inst=(Short if classic else Eleven)(ranked,folder)
    numbers=lift(ranked)
    for k,i in enumerate(order):
        g=tops[i]
        numbers[k][g]+=512-(1<<g)
        numbers[k][9]+=(1<<g)-512
        need(max(range(10),key=numbers[k].__getitem__)==g,'favorite lift')
    inst.v,inst.trim=zip(*(row_tables(tuple(row)) for row in numbers))
    ans=physical(order,inst.solve(trace=trace))
    verify_original(raw,ans)
    return ans

def verify(folder,classic):
    import pure
    groups=inventory()
    need(groups.keys()==pure.cases,'different universe')
    count=Counter()
    for k in sorted(groups):
        if (groups[k]!='bank' if classic else '1' in k[1:5]):continue
        key,stats,_=pure.check_file(folder/(k+'.json.gz'))
        need(k==key,'wrong name')
        count.update(stats)
    n=26 if classic else 11
    need(n==sum(1 for k in groups if (groups[k]=='bank' if classic else '1' not in k[1:5])),'count')
    print('PASS. Checked',n,'files,',sum(count.values()),'records',dict(count))

def blocked_pair_tests():
    """Both transferred triples have blockers, including when b is a source."""
    from exercise import check_step
    for tail in (2,3):
        for source in (False,True):
            rows=[[1000,0,0,0,0,600,600,0,0,50],
                  [1200,500,500,600,0,0,0,0,600,50],
                  [0,20,20,330,330,340,460,460,10,100],
                  [0,20,20,460,460,10,330,330,340,100]]
            rows[tail][1:3]=[915,10] if source else [550,550]
            x=[1,6,56,448]
            inst=Eleven(parse(rows))
            need(inst.accepts(x) and inst.improve_path(x) is None,'preconditions')
            inc=inst.incoming(x)
            need(inc[1][0][0]==tail and bool(inc[1][0][1])==source,'wrong incoming edge')
            chosen={i:inc[i][0] for i in (2,3)}
            need(signature(x,(2,3),chosen)=='T3312s22xx','mutual pattern')
            y,how=inst.lookup(x,(2,3),chosen)
            need(how=='outside blocked' and y[tail]==(514 if source else 6),(how,y))
            check_step(inst,x,y)
    print('Four double-blocking tests passed with both arrow types and both possible tails.')

def off_tests():
    from exercise import profile,check_step
    seen=set()
    counts=Counter()
    for pat in roots():
        k=name(pat)
        n=len(pat[0])
        if not lives(pat) or 1 not in pat[1]:continue
        s0=n+pat[1].index(1)
        for order in permutations(N):
            if s0 not in order[:2]:continue
            roles=tuple(order.index(i) for i in N)
            s=roles[s0]
            b=1-s
            raw,x=profile(pat,order,include_early=True)
            c=roles[:n]
            z=x[s].bit_length()-1
            for i in N:raw[i][z]=1200 if i==s else 1320 if i==b else 0
            tests=[raw]
            if n==2 and b not in c:
                # In addition to the old arrow, exercise each possible
                # new claimant at a third source with a one-good tag.
                for tail in c:
                    fresh=[list(r) for r in raw]
                    for g in ITEMS[x[b]]:
                        for q in c:fresh[q][g.bit_length()-1]=0
                    fresh[tail][ITEMS[x[b]][0].bit_length()-1]=1140
                    tests.append(fresh)
            if n==3:
                j=c.index(b)+1
                v=c[j:]+c[:j]
                tags=[pat[0][roles.index(i)][1] for i in v]
                if 0 in tags[:2]:
                    old=not tags[0]
                    a,p=(v[1],v[0]) if old else (v[0],v[1])
                    for h in ITEMS[x[p]]:
                        row=[list(r) for r in raw]
                        for g in ITEMS[x[p]]:
                            row[a][g.bit_length()-1]=1160 if g==h else (2 if old else {2:100,3:29,4:16}[x[p].bit_count()])
                        tests.append(row)
            for row in tests:
                inst=Eleven(row)
                need(inst.accepts(x) and inst.improve_path(x) is None,('off path',k,row))
                inc=inst.incoming(x)
                chosen={i:next(u for u in inc[i] if u[0]==c[t-1]) for t,i in enumerate(c)}
                need(signature(x,c,chosen)==k,'case')
                y,r=inst.lookup(x,c,chosen)
                check_step(inst,x,y)
                seen.add(k)
                counts[r]+=1
    need(len(seen)==16,'missing off-cycle pattern')
    print('All 16 patterns with the singleton off-cycle.',sum(counts.values()),'tests',dict(sorted(counts.items())))

def tests():
    from exercise import profile,check_step
    groups=inventory()
    seen=set()
    counts=Counter()
    for pat in roots():
        k=name(pat)
        if groups.get(k,'bank')=='bank':continue
        n=len(pat[0])
        for order in permutations(N):
            if n>2 and set(order[:2])!={0,n-1}:continue
            roles=tuple(order.index(i) for i in N)
            raw,x=profile(pat,order,include_early=True)
            c=roles[:n]
            old=groups[k]=='old twice'
            alt=groups[k]=='alternating'
            tests=[raw]
            if old or alt:
                a=roles[2 if old else 1]
                p=roles[1 if old else 2]
                for h in ITEMS[x[p]]:
                    row=[list(r) for r in raw]
                    for g in ITEMS[x[p]]:
                        row[a][g.bit_length()-1]=1160 if g==h else (2 if old else {2:100,3:29,4:16}[x[p].bit_count()])
                    tests.append(row)
            for row in tests:
                inst=Short(row)
                need(inst.accepts(x) and inst.improve_path(x) is None,('path',k,row))
                inc=inst.incoming(x)
                chosen={i:next(u for u in inc[i] if u[0]==c[t-1]) for t,i in enumerate(c)}
                need(signature(x,c,chosen)==k,'case')
                y,r=inst.lookup(x,c,chosen)
                check_step(inst,x,y)
                seen.add(k)
                counts[r]+=1
    need(len(seen)==61,'incomplete coverage')
    print('All 61 omitted patterns exercised.',sum(counts.values()),'tests',dict(sorted(counts.items())))
    for v in ([[0]*3]*4,[[0]*6]*4,
              [[1,2,2,1],[0,3,0,1],[3,0,0,1],[0,0,1,5]]):
        construct(v)
    off_tests()
    blocked_pair_tests()
    print('PASS singleton exchanges and exact projections')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--classic',action='store_true',help='Use the 26-file inventory instead of 11')
    p.add_argument('--test',action='store_true')
    p.add_argument('--verify',action='store_true')
    p.add_argument('--trace',action='store_true')
    p.add_argument('--directory',type=Path)
    p.add_argument('file',type=Path,nargs='?')
    a=p.parse_args()
    if a.test:tests()
    if a.verify:verify(a.directory or HERE/'certified',a.classic)
    if not (a.test or a.verify):
        text=a.file.read_text(encoding='utf-8-sig') if a.file else sys.stdin.read()
        steps=[] if a.trace else None
        ans=construct(json.loads(text,parse_float=Fraction),a.directory or DEFAULT,steps,a.classic)
        result={'allocation':ans,'EFX0':True}
        if a.trace:result['ranked_lifted_masks']=steps
        print(json.dumps(result,indent=2))
