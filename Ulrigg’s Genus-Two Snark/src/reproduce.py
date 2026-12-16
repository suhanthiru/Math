"""Rebuild both genus-three gluings, write explicit data, and check controls."""
import json
from itertools import combinations
from maps import (B_CODE, DATA, OUT, adjacent, audit, boundary_counts, canon, check,
                  edges, encode, graph6, isomorphism, load_map, matching_check, trace)


def relabel(rot, p):
    check(sorted(p)==list(range(len(rot))))
    new = [None]*len(p)
    for i, row in enumerate(rot):
        new[p[i]] = [p[w] for w in row]
    return new


def glue(core, arms, attach):
    """Core sites numbered last, in arm order. Each arm site is last.
    attach[i] gives the FOUR arm endpoints in *core* cyclic order.
    A band joining two core sites becomes a direct edge between arms.
    """
    m = len(core)-len(arms)
    base = [m]
    for arm in arms:
        base.append(base[-1]+len(arm)-1)
    def target(x, y):
        if x < m:
            return x
        return base[x-m] + attach[x-m][core[x].index(y)]
    result = [[target(w,v) for w in row] for v,row in enumerate(core[:m])]
    for i, arm in enumerate(arms):
        check(canon(attach[i]) == canon(arm[-1][::-1]), "seam is not reversing")
        check(audit(arm)['opposite'][len(arm)-1] == [0,0])
        for v, row in enumerate(arm[:-1]):
            result.append([base[i]+w if w != len(arm)-1 else
                           target(core[m+i][attach[i].index(v)],m+i) for w in row])
    return result


def split(core, k):
    """Split the final k sites into opposite pairs, joining each pair of new vertices."""
    m = len(core)-k
    def endpoint(x,y):
        if x<m:
            return x
        return m+2*(x-m)+core[x].index(y)%2
    return adjacent(m+2*k, [(endpoint(u,v),endpoint(v,u)) for u,v in edges(core)] +
                    [(m+2*i,m+2*i+1) for i in range(k)])


def record(rot):
    return dict(rotation=rot, edges=edges(rot), faces=trace(rot), audit=audit(rot))


def save(name, value):
    (OUT/name).write_text(json.dumps(value,indent=1)+'\n',encoding='utf8')


def main():
    OUT.mkdir(exist_ok=True)
    controls = {}
    for name, genus in zip(('Bprime','G3','G4','G64','G76'),(1,3,4,3,4)):
        r, f = load_map(name)
        a = audit(r,f)
        check(a['genus']==genus and a['weak'] and (a['poly'] or name=='Bprime'))
        controls[name] = a
    # The even non-simple example is intentionally rejected by both facial tests
    # on pairs. Raw directed cycles from issue 1342, comment of 11 December.
    even = [[int(x) for x in line.split()] for line in (DATA/'even18.txt').read_text().splitlines()]
    turn = [{} for _ in range(18)]
    for f in even:
        for j, v in enumerate(f):
            turn[v][f[j-1]] = f[(j+1)%len(f)]
    nrot = []
    for d in turn:
        u = min(d)
        nrot.append([u,d[u],d[d[u]]])
    a = audit(nrot,even)
    check(a['genus']==2 and a['cycles'] and not a['weak'] and not a['poly'])
    controls['even18'] = a
    b, _ = load_map('Bprime')
    # Check the published labels against the graph6 code before relabeling.
    b0 = graph6(B_CODE)
    labels = [int(row.split()[1]) for row in (DATA/'ulrigg/Bprime/labels.txt').read_text().splitlines()[1:]]
    check(labels==[i for i in range(18) if i not in (13,16)])
    def image(x):
        return labels.index({13:3,16:6}.get(x,x))
    contracted = adjacent(16, [(image(i),image(j)) for i,j in edges(b0) if image(i)!=image(j)])
    check(contracted==list(map(sorted,b)))
    for x,y in [(3,13),(6,16)]:
        check({image(w) for w in b0[x] if w!=y} in (set(b[x][::2]),set(b[x][1::2])))
    core3 = relabel(b,[0,2,3,14,6,7,15,1,8,9,4,5,10,11,12,13])
    # Independent piece specification, local labels 0..19 in Sn7 order.
    s = [[6,2,20],[3,20,7],[8,9,0],[16,1,4],[8,5,3],[10,4,6],[18,5,0],
         [8,1,11],[7,2,4],[12,2,11],[5,11,13],[10,9,7],[17,9,15],[10,17,14],
         [15,16,13],[18,14,12],[14,19,3],[20,12,13],[19,15,6],[18,20,16],[0,17,1,19]]
    s0 = adjacent(20,[(u,v) for u,v in edges(s) if v!=20]+[(0,1),(17,19)])
    sh = boundary_counts(s,20)
    check(sh=={'1122':10,'1221':10} and audit(s)['weak'] and audit(s)['genus']==1)
    controls['arm'] = {**audit(s), 'support':sh}
    # The Petersen center has all three sites adjacent in a triangle.
    perm = [7,18,17,5,16,8,15,9,1,6,0,19,13,14,4,11,12,3,2,10,20]
    t = relabel([row[::-1] for row in s],perm)
    core64 = [[1,2,3],[5,6,0],[0,6,4],[4,5,0],
              [6,5,3,2],[1,3,4,6],[1,5,4,2]]
    cases = [('G3',core3,s,[[17,0,19,1],[17,0,19,1]],b0),
             ('G64',core64,t,[[3,18,10,7]]*3,graph6((DATA/'hog/10.04.sn.cyc4.g6').read_text()))]
    for name, core, arm, attach, source in cases:
        k = len(attach)
        center = split(core,k)
        yperm = isomorphism(center,source)
        check(yperm is not None and audit(core)['weak'] and audit(core)['genus']==3-k)
        if name=='G3':
            # Use the paper's specific marked edges, even when an automorphism
            # permits a different witness isomorphism.
            yperm=[0,7,1,2,10,11,4,5,8,9,12,14,15,17,3,13,6,16]
        check(list(map(sorted,relabel(center,yperm)))==source)
        assembled = glue(core,[arm]*k,attach)
        rot, faces = load_map(name)
        check(list(map(canon,assembled))==list(map(canon,rot)), f'{name} does not match')
        check(audit(assembled,faces)['poly'])
        save(name+'.json',dict(labels='zero-based',k=k,Y=encode(center),Y_to_source=yperm,
            core=record(core),arm=record(arm),S=encode(s0),arm_from_Sn7=list(range(21)) if k==2 else perm,
            attach=attach,final=record(assembled)))
    for name, rot in [('P',cases[1][-1]),('B',b0),('Sn7',s0),('even18',nrot),
                      ('G3',load_map('G3')[0]),('G64',load_map('G64')[0])]:
        cert = matching_check(rot)
        controls.setdefault(name,{})['perfect_matchings'] = len(cert)
        if len(cert)<100:
            save(name+'.odd.json',dict(graph6=encode(rot),matchings=cert))
    save('controls.json',controls)
    print(json.dumps(controls,sort_keys=True))


if __name__ == '__main__':
    main()
