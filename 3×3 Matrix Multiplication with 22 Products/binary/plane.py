from geo import *
import struct, time
def pg(row):
    i,lb,b=row
    if len(b)!=3:return
    seeds=[tuple(sorted(span(b)[1:]))]
    if tr(seeds[0][0]) or True: seeds.append(tuple(sorted(map(tr,seeds[0]))))
    return seeds
def tables():
    lines=line_table()
    ms=[1,17,273]
    q=lambda a,x:min(x,x^a)
    pts={a:[x for x in range(1,512) if x==q(a,x)] for a in ms}
    w={a:{x:i for i,x in enumerate(pts[a])} for a in ms}
    bounds={a:[bytearray(255) for _ in range(255)] for a in ms}
    for a in ms:
        for i,x in enumerate(pts[a]):
            bounds[a][i][i]=lines[tuple(sorted([a,x,x^a]))][1]
    gg=[[mul(g,x) for x in range(512)] for g in generators()]
    gg.append([tr(x) for x in range(512)])
    for row in tab():
        queue=pg(row)
        if not queue:continue
        lb=row[1]
        used=set(queue)
        while queue:
            v=queue.pop()
            for a in ms:
                if a in v:
                    rowp=[w[a][x] for x in v if x==q(a,x)]
                    assert len(rowp)==3
                    for i,j in permutations(rowp,2):
                        assert bounds[a][i][j] in (0,lb)
                        bounds[a][i][j]=lb
            for op in gg:
                u=tuple(sorted(map(op.__getitem__,v)))
                if u not in used:
                    queue.append(u)
                    used.add(u)
    for a in ms:
        m=bounds[a]
        assert all(all(s) for s in m)
        have=[i for i in range(255) if m[i][i]<21]
        print(a,Counter(m[i][j] for i in have for j in have if i!=j))
        print('degrees',Counter(sum(m[i][j]<20 for j in have if i!=j) for i in have))
        print('rank1 degree',Counter(sum(m[i][j]<20 for j in have if i!=j) for i in have if min(rk[pts[a][i]],rk[pts[a][i]^a])==1))
        Path('p%d.bin'%a).write_bytes(struct.pack('<255H',*pts[a])+b''.join(m))
if __name__=='__main__':tables()

