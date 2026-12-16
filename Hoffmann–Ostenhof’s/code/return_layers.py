"""Check a complementary switch with intersecting dihedral subgroups.

The permutation convention, vertex numbering and edge ordering are
the same as in odd_layers.py. This time a cyclic layer profile is
changed on all but one of the middle two-layer circuits.
"""
from pathlib import Path
import gzip, json
from inverse import cycles, direct, inverse, mul, powers, pair, require
from odd_layers import dihedral
from cayley_example import girth
from flows import valid

def test(p=5,q=7):
    x=direct([cycles(p),cycles(q),cycles(q)])
    t=list(range(q))
    t[-1],t[-2]=t[-2],t[-1]
    a=direct([bytes((-i)%p for i in range(p)),bytes(t),bytes(range(q))])
    X=powers(x)
    require(len(X)==p*q and len(powers(a))==2)
    l,b,c,r=[mul(mul(X[i],a),inverse(X[i])) for i in (-1,0,1,2)]
    H=dihedral(b,c)
    K=dihedral(l,r)
    S=H&K
    require(X[q]!=X[0] and X[q] in H,'transversal would be possible')
    common=dihedral(l,c)&dihedral(b,r)
    require(len(common)>1,'single switch would work')
    R=powers(mul(l,r))
    require(S<=set(R),'reflection')
    h=next(v for v in R[1:]+R[:1] if v in H)
    B=dihedral(b,mul(mul(h,c),inverse(h)))
    require(h in B,'wrong return group')
    require(len(S)==len(common)==p and len(H)==6*p and len(K)==4*p)
    require(h==powers(mul(b,c))[6] and h==R[2])
    info=dict(generators=[list(x),list(a)],projection=q,order_x=len(X),
              H=len(H),K=len(K),return_group=len(B),first_return=R.index(h),
              intersection=len(S),crossed_intersection=len(common))
    # BFS from the identity. Reconstruct the two horizontal strips.
    vertices=[X[0]];index={X[0]:0};adj=[]
    for g in vertices:
        row=[]
        for s in (x,X[-1],a):
            v=mul(g,s)
            if v not in index:
                index[v]=len(vertices);vertices.append(v)
            row.append(index[v])
        adj.append(row)
    n=len(vertices)
    layer=[v[p+q]-p-q for v in vertices]
    require(all(layer[a]==(layer[u]+1)%q and layer[c]==layer[u]
                for u,(a,b,c) in enumerate(adj)))
    g,bip=girth(adj)
    require(not bip and g>=14)
    info.update(n=n,girth=g)
    if (p,q)==(5,7):require(n==176400 and g==16,info)
    # A = 1, B = 2, C = 3. The five x-edge colors starting at -2
    # are A,C,A,C,A. Use a proper sequence on the unprescribed part.
    profile=[1,3,1]+[2 if i%2==0 else 3 for i in range(q-5)]+[1,3]
    require(len(profile)==q and all(c!=profile[i-1] for i,c in enumerate(profile)))
    info.update(profile=profile)
    active={index[v] for v in H}|{index[mul(v,x)] for v in H}
    E=[];before=[];after=[]
    for u,(f,_,w) in enumerate(adj):
        i=layer[u]
        E.append(pair(u,f))
        before.append(profile[i])
        after.append(2 if i==0 and u not in active else profile[i])
        if u<w:
            E.append((u,w))
            orig=profile[i]^profile[i-1]
            before.append(orig)
            after.append(1 if i in (0,1) and u not in active else orig)
    triples=sorted(zip(E,before,after))
    E,before,after=map(list,zip(*triples))
    require(len(E)==len(set(E))==3*n//2,'graph')
    require(valid(n,E,before) and valid(n,E,after),'colorings')
    idx={e:i for i,e in enumerate(E)}
    target=index[x]
    path=[0];steps=[]
    while path[-1]!=target:
        u=path[-1]
        # Start along the outer C-edge. This tests the computed return.
        opts=[(v,idx[pair(u,v)]) for v in adj[u]]
        v,j=next((v,j) for v,j in opts if after[j]==(3 if len(steps)%2==0 else 2))
        require(v!=0 and len(steps)<n,'no chord')
        path.append(v);steps.append(j)
    via=[v for v in path[1:] if v in active]
    require(via[0]==index[mul(h,x)],'predicted location',via[0])
    k=idx[(0,target)]
    values=after.copy()
    for j in steps+[k]:values[j]^=1
    require(valid(n,E,values,k),'failed deletion')
    info.update(hole=k,path_length=len(steps),first_hit=via[0])
    print(info,flush=True)
    info['path']=path
    for key,w in [('initial',before),('switched',after),('deleted',values)]:
        info[key]=''.join(map(str,w))
    return info

if __name__=='__main__':
    data=test()
    with Path('certificates/return_layers.json.gz').open('wb') as out:
        with gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as w:
            w.write((json.dumps(data,separators=(',',':'))+'\n').encode('ascii'))
