"""Verify the odd-generator example, including a coloring and one deletion.

Permutations act on the right. Vertices are in breadth-first order from
the identity for the generators x, x^{-1}, a. Edges are lexicographic
unordered endpoint pairs. The proof transports this witness to all x-edges.
"""
from pathlib import Path
import json
import gzip
from inverse import cycles, inverse, mul, powers, require, pair
from cayley_example import girth
from flows import valid

def product(*blocks):
    out=[]
    for block in blocks:
        m=len(out)
        out.extend(x+m for x in block)
    return bytes(out)

def dihedral(a,b):
    rotations=powers(mul(a,b))
    return set(rotations)|{mul(g,a) for g in rotations}

def make():
    x=product(cycles(3),cycles(7),cycles(7))
    a=product(bytes([0,2,1]),bytes([0,1,2,6,5,4,3]),cycles(*([1]*7)))
    identity=bytes(range(len(x)))
    require(len(powers(x))==21 and mul(a,a)==identity)
    r=powers(x)
    b=[mul(mul(z,a),inverse(z)) for z in r[:4]]
    h=dihedral(b[0],b[2])
    j=dihedral(b[1],b[3])
    d=dihedral(b[0],b[1])
    require(h&j=={identity},'orbit collision')
    require(r[7] in d and r[7]!=identity,'transversal obstruction')
    vertices=[identity]
    index={identity:0}
    adj=[]
    for v in vertices:
        row=[]
        for s in [x,inverse(x),a]:
            u=mul(v,s)
            if u not in index:
                index[u]=len(vertices)
                vertices.append(u)
            row.append(index[u])
        adj.append(row)
    n=len(vertices)
    g,bip=girth(adj)
    require(g==16 and not bip,'girth',g,bip)
    layer=[z[10]-10 for z in vertices]
    require(all(layer[u]==(layer[v]+1)%7 and layer[w]==layer[v]
                for v,(u,_,w) in enumerate(adj)),'projection')
    profile=[2,3,1,2,1,3,1]
    f={}
    for v,(u,_,w) in enumerate(adj):
        t=layer[v]
        f[pair(v,u)]=profile[t]
        f[pair(v,w)]=profile[t]^profile[t-1]
    E=sorted(f)
    require(len(E)==3*n//2 and valid(n,E,[f[e] for e in E]),'initial')
    def face(i,j):
        F=[]
        v=0
        seen=set()
        while v not in seen:
            seen.add(v)
            color=i if len(F)%2==0 else j
            u,=[u for u in adj[v] if f[pair(u,v)]==color]
            F.append(pair(u,v))
            v=u
        require(v==0 and len(F)%2==0,'not a face')
        return F
    P=face(2,1)
    Q=face(2,3)
    e=pair(0,index[x])
    require(set(P)&set(Q)=={e},'intersection')
    switched=f.copy()
    for t in Q:
        switched[t]^=1
    require(valid(n,E,[switched[t] for t in E]),'switch')
    deleted=switched.copy()
    for t in P:
        deleted[t]^=3
    hole=E.index(e)
    require(valid(n,E,[deleted[t] for t in E],hole),'deletion')
    info={'n':n,'girth':g,'order_x':len(r),'generators':[list(x),list(a)],
          'layer_colors':profile,'dihedral_orders':[len(d),len(h),len(j)],
          'face_lengths':[len(P),len(Q)],'deleted_edge':hole}
    print(info)
    for name,values in [('initial',f),('switched',switched),('deleted',deleted)]:
        info[name]=''.join(str(values[t]) for t in E)
    with Path('certificates/odd_layers.json.gz').open('wb') as out:
        with gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as w:
            w.write((json.dumps(info,separators=(',',':'))+'\n').encode('ascii'))

if __name__=='__main__':
    make()
