"""Exact instances and factorized proofs for the cycle-extension note.
Standard Python 3.10+. Run at repository root. No optimization package.
"""
import json,itertools,hashlib
from pathlib import Path
from fractions import Fraction as Q

def edge(u,v,w=1):
    if u==v:raise ArithmeticError('loop')
    return [min(u,v),max(u,v),w]

def save(base,name,doc):
    out=Path(base,'rim',name+'.json')
    out.parent.mkdir(parents=True,exist_ok=True)
    blob=(json.dumps(doc,separators=(',',':'),sort_keys=True)+'\n').encode('ascii')
    out.write_bytes(blob)
    print(out,len(blob),hashlib.sha256(blob).hexdigest())

def lifted():
    base=json.loads(Path('data/interface/control.jsonl').read_bytes().splitlines()[0])
    assert base['id']=='theta-64'
    y=base['x'];p=base['paths'];h=base['h'];d=16;r=2*d
    n=base['n'];N=n*r
    # Traverse arm t mod 3 one way for even t, the other way for odd t.
    # Each visit determines one heavy pair. Arcs close through light links.
    steps=[];visits=[0]*n
    for t in range(3*d):
        route=p[t%3][::1-2*(t%2)]
        for u in route:
            v=r*u+2*visits[u]
            visits[u]+=1
            steps.append((v+(t%2),v+1-(t%2)))
    x=[edge(u*r+i,u*r+(i+1)%r,d if i%2 else d-1)
       for u in range(n) for i in range(r)]
    x.extend(edge(steps[i-1][1],a) for i,(a,b) in enumerate(steps))
    save('data','lift-64-16',dict(n=N,den=d,x=sorted(x),
        groupsize=r,paths=p,scale=8*N,unit_offset=1))
    # Law on the quotient. One row per choice of doubled arm,
    # joining end and neighbor at that end. Uniform over these 12 choices.
    coarse=[]
    for i,s,j in itertools.product(range(3),[0,h],range(3)):
        if i==j:continue
        walk=[edge(arm[t],arm[t+1],1+int(a==i))
              for a,arm in enumerate(p) for t in range(h)]
        walk.extend(edge(p[(i+1)%3][v],p[(i+2)%3][v]) for v in [0,h])
        walk.append(edge(p[i][s],p[j][s],2))
        coarse.append(sorted(walk))
    # For each used coarse edge choose one of its actual light links uniformly,
    # independently, to carry its entire multiplicity. The same conditional
    # rim table applies in all the groups. Rows are [mask, single, double].
    inside=[[[],(1<<r)-1,0]]
    for i,j in itertools.product(range(d),repeat=2):
        a,b=2*i,2*j+1
        if a<b:
            mask=((1<<b)-1)^((1<<a)-1)
        else:
            mask=(((1<<r)-1)^((1<<a)-1))|((1<<b)-1)
        other=((1<<r)-1)^mask
        heavy=sum(1<<u for u in range(0,r,2))
        if (mask&heavy).bit_count()>(other&heavy).bit_count():
            mask,other=other,mask
        inside.append([[a,b],other,mask])
    tour=p[0]+[p[1][-1],p[2][-1]]+p[1][-2::-1]+p[2][:-1]
    save('cert','lift-64-16',dict(y=y,den=2,rows=coarse,choices='one_label_uniform_per_used_edge',
        rim=inside,tour=[v*r+i for v in tour for i in range(r)],
        LP=8*N*3*h+N,TSP=8*N*(4*h-2)+N))

def obstruction():
    h=9;d=2*h;length=4*h*(h-1);r=2*d+length-1;n=r+1;hub=r
    # Alternate a deficit edge and a unit. One unit becomes a long path.
    # Deficit 0 starts the block priced 1, and the last h-1 are unpriced.
    middle=h+(h-1)//2
    edges=[];cost=[];spokes=[];sets=[]
    positions=[];selected=[];unselected=[];prices=[]
    z=0
    for i in range(d):
        positions.append(z)
        z+=1+(length if i==middle else 1)
    assert z==r
    for i,z in enumerate(positions):
        v=positions[(i+1)%d]
        prices.append(4*h*int(i<=h))
        if i==middle:
            prices.extend([1]*length)
        else:
            prices.append(0)
        # Price a zero-length unit pair through its cut.
        if i<=h and not i%2:sets.append(([z+1,v],4*h))
        if i==middle:
            for t in range(1,length,2):
                sets.append(([z+1+t],1))
    sets.append(([hub],4*h*h))
    dt=[0]*r
    for vertices,w in sets[:-1]:
        for i in vertices:dt[i]=w
    for i in range(r):
        edges.append(edge(i,(i+1)%r,d-int(i in positions)))
        cost.append(edge(i,(i+1)%r,prices[i]))
    for z in positions:
        for i in (z,z+1):
            spokes.append(i)
            edges.append(edge(i,hub,1))
            cost.append(edge(i,hub,4*h*h+dt[i]))
    selected=[positions[h]+1]+[v+j for v in positions[h+1:] for j in (0,1)]+[positions[0]]
    unselected=sorted(set(spokes)-set(selected))
    # 2/3 mass on one selected pair, 1/3 on two doubled unselected spokes.
    rows=[[2,u,v,1] for u,v in zip(selected[:h],selected[h:])]
    rows.extend([1,u,v,2] for u,v in zip(unselected[:h],unselected[h:]))
    scale=8*n
    save('data','cap-9',dict(n=n,h=h,den=d,x=sorted(edges),cost_graph=sorted(cost),
        scale=scale,unit_offset=1))
    # The positive metric is scale times the shortest-path metric plus 1
    # off the diagonal. Add 1/2 to each singleton in the dual.
    val=16*h*h*scale+n
    save('cert','cap-9',dict(rows=rows,dual=sets,LP=val,TSP=val,
        tour=[hub]+list(range(1,r))+[0],conditional_gt_4LP_over_3=str(Q(4,3)*(scale-n))))

if __name__=='__main__':
    lifted()
    obstruction()
