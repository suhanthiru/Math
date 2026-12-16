"""Differential and negative tests. Only Python stdlib and the four search executables."""
import json
import random
import re
import subprocess
from itertools import combinations
from maps import (adjacent,check,edges,encode,graph6,graph_ok,audit,trace,compare_fs,
                  load_map,boundary_counts,OUT)
from run import exe,catalog

def exhaustive(r):
    """Enumerate every local sign vector modulo reflection, no search tree/pruning.

    All vertices but the first are cubic. Index darts by twice undirected edge
    index, plus 1 for reversal. Use the PRECEDING neighbor at the head.
    """
    graph_ok(r)
    n=len(r)
    E=edges(r)
    twin=lambda d:d^1
    number={(x,y):2*i+(x>y) for i,(a,b) in enumerate(E) for x,y in [(a,b),(b,a)]}
    pos=[[number[v,w] for w in row] for v,row in enumerate(r)]
    step=[None]*(2*len(E))
    for row in pos:
        for i,d in enumerate(row):
            step[twin(d)]=row[i-1]
    totals=[0,0,0]
    signatures=[]
    for i in range(1<<(n-1)):
        # Gray order. Toggle the turn at exactly one vertex after the first map.
        if i:
            a,b,c=pos[(i&-i).bit_length()]
            step[a^1],step[b^1],step[c^1]=(b,c,a) if step[a^1]==c else (c,a,b)
        which=[0]*len(step)
        f=0
        for d in range(len(step)):
            if not which[d]:
                f+=1
                while not which[d]:
                    which[d]=f
                    d=step[d]
        if f!=len(E)-n:
            continue
        if any(len({which[d] for d in row})!=len(row) for row in pos):
            continue
        pairs={tuple(sorted((which[d],which[d+1]))) for d in range(0,len(step),2)}
        if len(pairs)!=len(E) or any(u==v for u,v in pairs):
            continue
        w=[which[d] for d in pos[0]]
        t=sum(tuple(sorted((w[i],w[i+2]))) in pairs for i in (0,1))
        totals[t]+=1
        signs=i^(i>>1)
        rot=[row[::-1] if v and (signs>>(v-1))&1 else row for v,row in enumerate(r)]
        fcheck=audit(rot)
        check(fcheck['weak'] and fcheck['genus']==1 and sum(fcheck['opposite'][0])==t)
        signatures.append(dict(flip=hex(signs),contacts=t,poly=fcheck['poly']))
    return totals,signatures

def by_code(r):
    return sorted(edges(r),key=lambda e:e[::-1])

def modify(code,marks):
    """One contraction, or subdivision of two edges, with alternating ports."""
    r=graph6(code)
    cut=[by_code(r)[m] for m in marks]
    remove=set()
    if len(marks)==1:
        x,y=cut[0]
        remove={x,y}
        side=[[w for w in r[v] if w not in remove] for v in cut[0]]
    else:
        side=cut
    ports=[a for p in zip(*side) for a in p]
    keep=[v for v in range(len(r)) if v not in remove]
    order={v:i+1 for i,v in enumerate(keep)}
    s=[[order[v] for v in ports]]
    for v in keep:
        s.append(sorted(0 if w in remove or tuple(sorted((v,w))) in cut else order[w]
                        for w in r[v]))
    graph_ok(s)
    return s

def controls():
    # The first cyclic incidence graph is Heawood. Vary the third offset
    # and split contracted edges differently. Also test random cubic graphs.
    rng=random.Random(261212823)
    for m,j in [(7,3),(8,3),(9,4)]:
        r=adjacent(2*m,[(i,m+(i+t)%m) for i in range(m) for t in (0,1,j)])
        yield encode(r),[0,1,2] if m==7 else [0]
        for a,b in [(1,m+1),(1,m+j)]:
            # The two endpoints 0 and m. Change one pair of neighbors.
            a=(-a)%m
            ed=set(edges(r))
            ed-={(0,b),(a,m)}
            ed|={(0,a),(m,b)}
            s=adjacent(2*m,ed)
            if no_tri(s):
                yield encode(s),[by_code(s).index((0,m))]
    for n in (8,10,12,14,16):
        for k in range(3):
            ed={tuple(sorted((v,(v+1)%n))) for v in range(n)}
            p=list(range(n))
            while True:
                rng.shuffle(p)
                s=adjacent(n,ed|{tuple(sorted(p[i:i+2])) for i in range(0,n,2)})
                if all(len(row)==3 for row in s) and no_tri(s):
                    break
            yield encode(s),sorted(rng.sample(range(3*n//2),3))
    yield catalog(10).read_text().strip(),list(range(15))

def no_tri(r):
    return all(set(r[x]).isdisjoint(r[y]) for x,y in edges(r))

def reference_mask(code):
    r=graph6(code)
    cycles=set()
    def paths(p):
        if len(p)>3 and p[0] in r[p[-1]]:
            cycles.add(frozenset(tuple(sorted(e)) for e in zip(p,p[1:]+p[:1])))
        if len(p)<5:
            for w in r[p[-1]]:
                if w not in p:
                    paths(p+[w])
    for v in range(len(r)):
        paths([v])
    ans=0
    for i,e in enumerate(by_code(r)):
        forced=[c-{e} for c in cycles if sum(any(v in f for f in c) for v in e)!=1]
        if all(len(c&d)<2 for c,d in combinations(forced,2)):
            ans+=1<<i
    return ans

def compare():
    tests=list(controls())
    ls=[];raw=b''
    for code,ms in tests:
        r=graph6(code)
        check(no_tri(r) and all(len(row)==3 for row in r))
        expected=reference_mask(code)
        ls.append((code,ms,expected))
        raw+=(code+'\n').encode()
    for name in ['screen','recheck']:
        p=subprocess.run([exe(name)],input=raw,capture_output=True,check=True)
        check(p.stdout==''.join(f'{c} {m:x}\n' for c,_,m in ls if m).encode())
    cases=[]; total=hits=0
    for c,ms,mask in ls:
        for m in ms:
            s=modify(c,[m])
            tot,sigs=exhaustive(s)
            total+=1<<(len(s)-1)
            hits+=sum(tot)
            check(not sigs or mask&(1<<m))
            inp=f'{c} {1<<m:x}\n'.encode()
            p=subprocess.check_output([exe('rotation'),'kept'],input=inp).decode()
            direct=re.findall(r'contacts=\[(\d+), (\d+), (\d+)\]',p)
            check((list(map(int,direct[0])) if direct else [0]*3)==tot,(c,m,tot,direct))
            for opt in ([],['--no-force']):
                q=subprocess.run([exe('paths')]+opt,input=inp,capture_output=True,check=True)
                nums=list(map(int,q.stdout.split()))
                check(nums[0]==1 and nums[-1]==sum(tot))
                if opt:
                    check(nums[2]==1<<(len(s)-1))
            cases.append(dict(code=c,mark=m,passed=bool(mask&(1<<m)),maps=sigs))
    check(hits>0)
    print(len(cases),'contractions',total,'sign vectors',hits,'maps',flush=True)
    return dict(contractions=cases,sign_vectors=total,hits=hits)

def arms():
    ans=[]
    for line in (OUT/'outer.log').read_text().splitlines():
        if line.startswith('#'):
            continue
        match=re.match(r'\d+ (\S+) \[(\d+), (\d+)\] order=0 g=1 contacts=\[(\d+), (\d+), (\d+)\]',line)
        check(match is not None)
        code=match[1];pair=[int(match[2]),int(match[3])]
        s=modify(code,pair)
        totals,sigs=exhaustive(s)
        check(totals==list(map(int,match.groups()[3:])))
        ans.append(dict(code=code,marks=pair,maps=sigs,counts=boundary_counts(s,0)))
        check(set(ans[-1]['counts'])=={'1122','1221'})
        print(code,pair,totals,ans[-1]['counts'],flush=True)
    check(len(ans)==8)
    return ans

def mutations():
    r,fs=load_map('G3')
    check(compare_fs([f[::-1] for f in fs],trace(r,-1)))
    check(not compare_fs(fs,trace(r,-1)))
    check(audit([row[::-1] for row in r])['poly'])
    for v in range(len(r)):
        q=r.copy()
        q[v]=r[v][::-1]
        c=audit(q)
        check(c['genus']==4 and not c['cycles'])
    q=r.copy()
    q[0]=[r[0][1]]+r[0][1:]
    for bad in (lambda:audit(q),lambda:audit(r,fs[1:])):
        try:
            bad()
        except ValueError:
            pass
        else:
            raise AssertionError('mutation accepted')
    return dict(mirror=True,single_reversals=len(r),corrupt_data=2)

if __name__=='__main__':
    counts=compare()
    counts.update(negative_tests=mutations(),arms=arms())
    (OUT/'differential.json').write_text(json.dumps(counts,indent=2)+'\n')
