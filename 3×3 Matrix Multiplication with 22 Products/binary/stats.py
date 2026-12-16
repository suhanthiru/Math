from geo import *
import struct
def reps():
    for data in struct.iter_unpack('<69H',Path('schemes.bin').read_bytes()):
        yield list(zip(data[::3],data[1::3],map(tr,data[2::3])))
def classify():
    ct=Counter();ct2=Counter();e=Counter();rr=Counter();cc=Counter();cta=Counter()
    for s in reps():
        modes=list(zip(*s))
        sets=[set(k for k,v in Counter(m).items() if v==2) for m in modes]
        cta[tuple(sorted(map(len,sets)))]+=1
        for h,(a,b,c) in enumerate(zip(sets,sets[1:]+sets[:1],sets[2:]+sets[:2])):
            for x,y in product(a,b):
                t=any(p[h]==x and p[h-2]==y for p in s)
                ct[(t,rk[x],rk[y],rk[mul(x,y)])]+=1
            for x in a:
                dirs=[p[h] for p in s if p[h]!=x]
                dup=21-len({min(d,x^d) for d in dirs})
                k=sum(min(rk[d],rk[x^d])==1 for d in dirs)
                rr[rk[x],k]+=1
                cc[rk[x],dup]+=1
        for p in s:
            hit=[i for i,x in enumerate(p) if x in sets[i]]
            e[len(hit)]+=1
            if len(hit)==2:
                h=next(i for i in range(3) if i not in hit)
                x,y=p[h-2],p[h-1]
                ct2[tuple(sorted([rk[x],rk[y]]))+(rk[mul(x,y)],)]+=1
    print('pairs',sorted(ct.items()))
    print('wedge',sorted(ct2.items()),'hit',e)
    print('rank1',sorted(rr.items()))
    print('dups',sorted(cc.items()))
    print(cta.most_common(20))
if __name__=='__main__':classify()

