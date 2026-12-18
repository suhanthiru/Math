from collections import Counter,defaultdict
def build(start):
    a=Counter({(0,0,0,0,0):1})
    for m in range(start,44):
        for z in ([1,-1] if m%2==0 else [0]):
            b=a.copy()
            for (s,r,k,t,d),num in a.items():
                for j in range(1,(43-s)//m+1):
                    b[s+j*m,r+z*j,k+j,t+j*(m%2),d+j*((m==1) if start==1 else (m==2)*z)]+=num
            a=b
    return a
def stats():
    pg=build(2);br=build(1)
    print(len(pg),len(br),flush=True)
    loops=[[] for _ in range(44)]
    for (s,r,k,t,d),c in pg.items():loops[s].append((r,k,t,d,c))
    arcs=[{} for _ in range(44)]
    for (s,r,k,t,d),c in br.items():
        for j in range(s,44):arcs[j][r,k,t,d]=arcs[j].get((r,k,t,d),0)+c
    print([len(x) for x in loops],len(arcs[-1]),flush=True)
    ok=Counter();tot=legal=0
    for i in range(22):
        for j in range(i,44-i):
            for l,(a,k1,t1,d1,c1) in enumerate(loops[i]):
                for r,(b,k2,t2,d2,c2) in enumerate(loops[j]):
                    if i==j and r>l:break
                    x=c1*(c1+1)//2 if i==j and l==r else c1*c2
                    for (g,k,w,t),c in arcs[43-i-j].items():
                        tot+=x*c
                        e=-a-b-g
                        n=2*k1+k;m=2*k2+k
                        if not -6<=e<=3 or abs(a-b)>w or (a-b+w)%2 or min(n,m)+abs(e)<4:continue
                        legal+=x*c
                        if t>21+2*e:continue
                        both=min(n,m,(n+m)//2-t)
                        q=min(t,(n+m)//2-t)
                        if 45*(n+e*e)-8*(d1+e*t)>172-3*n+both**2+(4*((n+abs(e)-2*t1-t+q)//4))**2:continue
                        if 45*(m+e*e)-8*(d2+e*t)>172-3*m+both**2+(4*((m+abs(e)-2*t2-t+q)//4))**2:continue
                        ok[e,min(n,m),max(n,m),t]+=x*c
        print(i,tot,legal,sum(ok.values()),flush=True)
    print(len(ok),ok.most_common(30),flush=True)
if __name__=='__main__':stats()
