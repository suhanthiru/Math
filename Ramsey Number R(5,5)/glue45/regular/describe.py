from collections import defaultdict,Counter
c,d=defaultdict(list),defaultdict(list)
for row in open('survive.txt'):
    n,i,m,s,h,q,z=row.split()
    t=int(m)
    if n=='10':
        c[t].append((-17*t+2*sum(int(v)**2 for v in s),int(i),s))
    elif t<=30:d[t-10].append((3*int(z),int(i),s))
for t in c:
    a=sorted(c[t]);b=sorted(d[t])
    print(t,Counter(e for e,i,s in a),Counter(e for e,i,s in b),a[0][0]+b[0][0],a[-1][0]+b[-1][0])
