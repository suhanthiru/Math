"""Mixed spoke lengths. Check all local patterns and the component estimate."""
from fractions import Fraction as F
from itertools import combinations, product
from check_degree_two_obstruction import host, local
from check_joint_omissions import comp


def legal(x,y,z):
    tot=x+y+z
    return tot%2==0 and min(2-tot+2*w for w in (x,y,z))>=0


def mixed(L):
    E,colors,arms=host()
    lengths=[L if j in sum(arms,[]) else L+1 for j in range(21)]
    c=F(3*L,L-2)
    price=21*(1+c)
    lower=28+1+21*c+21
    assert lower/price==F(4,3)+F(L-44,21*(4*L-2))
    if L==46:assert lower/price==F(4,3)+F(1,1911)
    n=42
    paths=[]
    ports=[[] for _ in range(14)]
    for j,(a,b) in enumerate(E):
        l=lengths[j]
        row=[2*j]+list(range(n,n+l-1))+[2*j+1]
        n+=l-1
        paths.append(list(zip(row,row[1:])))
        ports[a].append((2*j,colors[j]))
        ports[b].append((2*j+1,colors[j]))
    for i in range(3):
        degree=[0]*n
        W=[]
        for j,path in enumerate(paths):
            W+=path*(1+(colors[j]==i))
        value=sum(c/lengths[j]*len(p)*(1+(colors[j]==i)) for j,p in enumerate(paths))
        for group in ports:
            for (a,ca),(b,cb) in combinations(group,2):
                if i in (ca,cb):
                    W.append((a,b))
                    value+=1
        for a,b in W:
            degree[a]+=1
            degree[b]+=1
        assert all(k in (2,4) for k in degree)
        assert len(set(comp(n,W)))==1
        assert value==price*F(4,3)
    print("Ordinary rows at order",n,"and restricted price bound",lower/price)


def classes():
    E,_,arms=host()
    count=0
    entries=0
    for marks in product([(1,1,1),*product([0,2],repeat=3)],repeat=3):
        h=sum(x[0]!=1 for x in marks)
        if not (legal(*(x[0] for x in marks)) and legal(*(2-x[2] for x in marks))):
            continue
        assert h in (1,3)
        hp=comp(14,[e for j,e in enumerate(E) if not any(j in a and x[0]!=1 for a,x in zip(arms,marks))])
        assert sorted(hp.count(i) for i in set(hp))==([2,2,10] if h==1 else [1,1]+[2]*6)
        # The contribution to 2 k - 2 |B| + b from each empty
        # component is bounded using only the cities counted in b.
        scores=[]
        for digits in marks:
            for i in range(2):
                a,b=2-digits[i],digits[i+1]
                cand=[]
                for u,v in product(range(3),repeat=2):
                    if legal(a,u,v) and legal(b,u,v):
                        bad=int(1 not in (a,u,v))+int(1 not in (b,u,v))
                        empty=int(a==b==u==v==2)
                        if empty:assert bad==2
                        cand.append((bad,empty))
                        entries+=1
                assert cand
                scores.append(min(x-2*y for x,y in cand))
        if h==1:
            hubpenalty=0
        else:
            hubpenalty=sum(1-2*int(all(item==2 for item in g)) for g in
                           [[x[0] for x in marks],[2-x[2] for x in marks]])
        assert 2*len(set(hp))+sum(scores)+hubpenalty>=2+4*h
        # Each eligible class has 3 full ends, at least 2 touched.
        assert 2*2*h>=3*h+1
        count+=1
    print("Hub-compatible class orientations",count,"local digon extensions",entries)


if __name__=="__main__":
    classes()
    local()
    mixed(4)
    mixed(46)
