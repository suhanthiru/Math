from collections import Counter,defaultdict
host={};match=defaultdict(list)
for line in open('cross.txt'):
    t,*row=line.split();i,*v=map(int,row)
    if t=='T': host[i]=v
    else: match[i].append(tuple(v))
def targets(ids):
    types=set(t for i in ids for t in host[i])
    x=Counter(i for i,l in match.items() for t,mask in l if t in types)
    return sorted(x.items())
for i in range(6):
    print(i,Counter(host[i]),targets([i]))
for a in [[0,3],[0,3,4],[0,1,3,4],[0,1,2,3,4],[0,1,2,3,4,5]]:
    print(a,targets(a))
for i in range(24):
    hits=Counter(t for v in match.values() for t,mask in v)
    print('A',i,sum(hits[t]>0 for t in host[i]))

G=[list(map(int,line.split()))[1:] for line in open('discovery18.txt')]
for regs in [(0,3),(1,2),range(6)]:
    good={t for i in regs for t,_ in match[i]}
    print('regular roots',regs)
    for i in range(24):
        print(i,sum(hits[t]>0 for t in host[i]),sum(t in good and G[i][j].bit_count()==10 for j,t in enumerate(host[i])),sum(1 for t,_ in match[i] if t in {u for k in regs for u in host[k]}))
