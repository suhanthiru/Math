"""Auditable Tait certificates for the half-turn quotient search.

In the ordinary case the digits give a perfect matching on the small
sphere dual. Check the matching explicitly on the large cubic graph,
and check every complementary circuit directly. The alternate format
starts with ! and gives one matching digit per large graph vertex.
"""
from collections import Counter
from itertools import permutations,zip_longest
import argparse, gzip, hashlib, json, subprocess
from lift import Sphere,key,girth6
from maps import check, audit, OUT, ROOT, encode
from run import exe, BIN

def check_matching(Y,mate):
    check(len(Y)==len(mate) and all(len(row)==len(set(row))==3 for row in Y))
    check(all(b in Y[a] and a!=b and mate[b]==a for a,b in enumerate(mate)))
    # Delete the prescribed matching and alternately color the remaining
    # circuits. Edge reciprocity and three distinct colors are checked last.
    used=[False]*len(Y)
    color=[{b:0} for b in mate]
    for start in range(len(Y)):
        if used[start]:
            continue
        i,x,c=start,-1,1
        while not used[i]:
            used[i]=True
            y=next(z for z in Y[i] if z!=mate[i] and z!=x)
            color[i][y]=color[y][i]=c
            c=3-c
            x,i=i,y
        check(i==start and c==1,'odd complement')
    check(all({color[i][j] for j in r}=={0,1,2} for i,r in enumerate(Y)))

def from_small(S,digits):
    check(len(digits)==S.t and set(digits)<=set('012'))
    ans=[]
    for i,c in enumerate(digits):
        a=S.ts[i]
        j=int(c)
        e=key(a[j],a[(j+1)%3])
        check(e!=(0,1) and e not in S.spike)
        target=S.adj[i][j]*2
        bit=int(e in S.twist)
        ans.extend([target+bit,target+(bit^1)])
    # The f invariant edges and the mark belong to the matching.
    for i in range(S.t,S.t+S.f+1):
        ans.extend([2*i+1,2*i])
    return ans

def direct(Y):
    """Find a witness if not supplied by the symmetric matching search."""
    color={}
    for j,w in enumerate(Y[0]):
        color[key(0,w)]=j
    def solve(U):
        if not U:
            return dict(color)
        v=max(U,key=lambda x:(sum(key(x,y) in color for y in Y[x]),-x))
        row=[key(v,x) for x in Y[v]]
        assigned=[color[e] for e in row if e in color]
        if len(set(assigned))!=len(assigned):
            return None
        rest=[e for e in row if e not in color]
        for cs in permutations(sorted(set(range(3))-set(assigned))):
            color.update(zip(rest,cs))
            result=solve(U-{v})
            if result is not None:
                return result
            for e in rest:del color[e]
        return None
    a=solve(set(range(1,len(Y))))
    check(a is not None,'requires investigation')
    return '!'+''.join(str(next(j for j,w in enumerate(r) if a[key(i,w)]==0)) for i,r in enumerate(Y))

def verify(line,word,produce,deep):
    S=Sphere(line)
    R,Y=S.lift()
    if word=='-' and produce:
        word=direct(Y)
    if word.startswith('!'):
        check(len(word)==len(Y)+1 and set(word[1:])<=set('012'))
        mate=[Y[i][int(c)] for i,c in enumerate(word[1:])]
    else:
        mate=from_small(S,word)
    check_matching(Y,mate)
    if deep:
        a=audit(R)
        check(a['genus']==1 and a['weak'])
        check(all(len(F) in (5,6,7) for F in __import__('maps').trace(R)))
    return word,S,Y

def run(N,produce,deep):
    paths=(BIN/f'sphere{N}.txt',BIN/f'colors{N}.txt')
    pp=OUT/f'matching{N}.gz'
    if produce:
        with paths[0].open('rb') as f,paths[1].open('wb') as g:
            q=subprocess.run([exe('cover')],stdin=f,stdout=g,stderr=subprocess.PIPE,check=True)
        print('matching search',q.stderr.decode().strip(),flush=True)
    doc={'bound':N,'orders':{},'fallback':[]}
    sha=hashlib.sha256()
    stats=Counter();num=0
    cert=open(paths[1],'rb') if produce else gzip.open(pp,'rb')
    output=gzip.GzipFile(filename=str(pp),mode='wb',mtime=0,compresslevel=6) if produce else None
    with paths[0].open('rb') as f,cert:
        for raw,c in zip_longest(f,cert):
            check(raw and c)
            sha.update(raw)
            num+=1
            word,S,Y=verify(raw.decode(),c.strip().decode(),produce,deep or num%4096==0)
            n=len(Y)
            check(n==4*S.n-6+2*S.f)
            stats[n]+=1
            if word.startswith('!'):
                doc['fallback'].append(dict(id=num,sphere=raw.decode().strip(),
                                            graph6=encode(Y) if n<63 else None,matching=word))
            if produce:
                output.write((word+'\n').encode())
            if num%10000==0: print(num,'colorings checked',flush=True)
    if output:output.close()
    doc['sha256']=sha.hexdigest()
    doc['orders']={str(i):stats[i] for i in sorted(stats)}
    doc['count']=num
    with (OUT/f'sphere{N}.log').open() as log:
        for k in range(4,N+1):
            n,b,t,h=map(int,log.readline().split())
            check(k==n and stats[4*k-2]==t and stats[4*k]==h)
        msg,v=log.readline().split()
        check(msg=='nodes' and int(v)>0)
    path=OUT/f'lift{N}.json'
    if produce:
        path.write_text(json.dumps(doc,indent=1)+'\n')
    else:
        check(json.loads(path.read_text())==doc)
    print('all',num,'verified,',len(doc['fallback']),'direct witnesses',doc['sha256'],flush=True)

def generate(N):
    with (BIN/f'sphere{N}.txt').open('wb') as f,(OUT/f'sphere{N}.log').open('wb') as log:
        subprocess.run([exe('sphere'),str(N)],stdout=f,stderr=log,check=True)

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('N',type=int)
    arg.add_argument('--generate',action='store_true')
    arg.add_argument('--produce',action='store_true')
    arg.add_argument('--deep',action='store_true')
    a=arg.parse_args()
    if a.generate:
        generate(a.N)
    run(a.N,a.produce,a.deep)
