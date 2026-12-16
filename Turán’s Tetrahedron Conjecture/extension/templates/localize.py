"""Finite tests for forcing the cells and the possible switches."""
from pairtags import *
def link_tests():
    stats=Counter()
    for s in ((1,1),(1,-1),(1,-1,1)):
        for x,d in links(s):
            g=tuple(a for a,b in x)
            stats[s,g]+=1
            if len(s)==2:
                assert len({between(s,x[0],x[1])[0]})==1
                same={p[0,1] for y,p in links(s) if tuple(a for a,b in y)==g}
                assert len(same)==1
            if s==(1,1):continue
            j=next((k for k in range(len(s)-1) if g[k]==g[k+1]),len(s)-1)
            z=(g[0]+1)%3
            ideal=tuple(((z-s[min(j,k)])%3,(z+s[min(j,k)])%3) for k in range(len(s)))
            flipped=tuple((a,z) for a,b in ideal)
            assert x==ideal or x==flipped,(s,x)
            for (a,b),m in d.items():
                assert all(zz(m,i,t)==base(s,3*j+z,3*a+i,3*b+t) for i,t in product(C,repeat=2))
    print('extensions',sorted(stats.items()))
    assert len(stats)==8 and set(stats.values())=={2}
def span_tests():
    stats=Counter()
    for n in range(1,6):
        for s1 in product((1,-1),repeat=n-1):
            s=(1,)+s1
            for i in range(n):
                for j in range(i,n):
                    for t in range(n):
                        # All slots are mandatory witnesses except possibly t.
                        needed=set((i,j,t))
                        if i==j:
                            if i<n-1:
                                if -s[i] not in s[i+1:]:continue
                                needed.add(s.index(-s[i],i+1))
                            relation='same' if i<n-1 else 'last'
                        elif j==i+1 and s[j]!=s[i]:relation='adj'
                        elif j>i+1 and s[i]==s[j] and -s[i] in s[i+1:j]:
                            needed.add(s.index(-s[i],i+1));relation='far'
                        elif j>i+2 and s[i]!=s[j] and -s[i] in s[i+1:j]:
                            k=s.index(-s[i],i+1)
                            if s[i] not in s[k+1:j]:continue
                            needed.update((k,s.index(s[i],k+1)));relation='far'
                        else:continue
                        if needed!=set(range(n)):continue
                        for b in C:
                            v=3*i;w=3*j+b
                            Q=possibilities(s,v,w)
                            N=Q[0]
                            for B in Q:
                                def change(jj):
                                    return any((a in N)!=(a in B) for a in range(3*jj,3*jj+3))
                                allowed=(i==j and (b==0 or relation=='last')) or (relation=='adj' and b!=0)
                                assert not change(i) or allowed,(s,v,w,B,t)
                                assert change(t)==(change(i) and not (relation=='adj' and b==(-s[i])%3 and t>=j)),(s,v,w,B,t)
                            stats[n]+=1
    print('witness projections',stats)
    for n in range(1,9):
        s=tuple((-1)**t for t in range(n))
        stats=Counter()
        for i in range(n):
            for j in range(i,n):
                for b in C:
                    v=3*i;w=3*j+b
                    Q=possibilities(s,v,w)
                    assert len(Q)==1+int((i==j and (b==0 or i==n-1)) or (j==i+1 and b!=0))
                    stats[len(Q)]+=1
        print('length',n,stats,flush=True)
if __name__=='__main__':
    link_tests()
    span_tests()
