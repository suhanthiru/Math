"""Regenerate the split line reduction, emit the final row systems for Rust."""
from splitcheck import *
def targets(v,p,s,c):
    g=[xx(u,b)for u,b,l in p]
    r=span(g);a=[0]*len(p)
    for q,z in zip(s,c):
        for j in bits(r.index(q)):a[j]^=z
    return [(((v if u&1 else 0)^(v<<3 if u&2 else 0))<<3,tr(b),tr(y<<3))
                 for (u,b,l),y in zip(p,a)]
def highterm(a,b,c):
    return (tr(sum(n<<(3*i)for i,n in enumerate(a)))<<3,tr(sum(n<<(3*i)for i,n in enumerate(b))),tr(c[0]<<3|c[1]<<6))
def finalsets(cases=None):
    stat=Counter();out=set();subsets=set()
    for i,t,k,l,p,h in alive(cases):
        o=[options(t,s,e,y)for (v,s),(e,y)in zip(l,p)]
        c=force(l,h);hi=highvalue(h,t)
        sub=[[(value(q,s,cs,t),q,d)for q,d in opt]for (v,s),opt,cs in zip(l,o,c)]
        assert all(sub)
        subsets.add((i,t));stat['choices']+=1
        for vals in product(*sub):
            tgt=xor_sum(u for u,q,d in vals)
            for m,y in enumerate(span(hi)):
                stat[str(k)+'_tested']+=1
                if y!=tgt:continue
                stat[str(k)+'_survive']+=1
                assert k==2
                r=[highterm(*q)for q in h]
                delta=[];mask=m
                for (v,s),cs,(_,q,d)in zip(l,c,vals):
                    mask|=sum((b<<(j+len(r))) for j,(_,_,b)in enumerate(q))
                    delta.extend(u<<len(r) for u in d)
                    r.extend(targets(v,q,s,cs))
                assert len(r)==18 and len(delta)==k
                out.add(tuple([0,len(r),k+2,*delta]+[v for row in r for v in row]))
                print('candidate',i,t,mask,len(set((u,b)for u,b,y in r)),flush=True)
    stat['signatures']=len(subsets);stat['sets']=len(out)
    return sorted(out),dict(stat)
def write(f,sets):
    with f.open('w',encoding='ascii',newline='\n')as fp:
        for row in sets:print(*row,file=fp)
if __name__=='__main__':
    a,h=finalsets();write(Path('splitfinal.txt'),a)
    print(h,flush=True)

