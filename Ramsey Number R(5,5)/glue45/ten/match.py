from extract import *
def shape(g,x):
    return tuple(sorted(((g[i]&x).bit_count(),tuple(sorted((g[j]&x).bit_count() for j in range(len(g)) if g[i]&x>>0 & (1<<j)))) for i in range(len(g)) if x>>i&1))
def marked(lines):
    for line in lines:
        g=decode(line.strip())
        if min(x.bit_count() for x in g)<10:continue
        yield g,[(x.bit_count()-10,shape(g,x)) for x in g if x.bit_count()>10]
if __name__=='__main__':
    low=set()
    for e in [106,107]:
        for g,ls in marked(open('r4521.'+str(e)+'.raw')):low.update(ls)
    print('link shapes',Counter(v for v,s in low))
    for e in (122,121,120,119):
        tab=Counter()
        for g,ls in marked(open('r4523.'+str(e)+'.raw')):
            tab[sum(v*v for v,_ in ls),sum(v for v,s in ls if (v,s) in low),sum(v==2 and (v,s) in low for v,s in ls),len(ls)]+=1
        print(e,'profiles',sum(tab.values()), max(x for x,y,z,w in tab), max(y for x,y,z,w in tab),max(z for x,y,z,w in tab),'minimum slots',min(w for x,y,z,w in tab))
        print(sorted(tab.items(),reverse=True)[:15],flush=True)
