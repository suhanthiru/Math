"""Independent absolute checks of every stored flow and cyclic 6-connectivity."""
import json,gzip,sys,subprocess
from pathlib import Path
from hashlib import sha256

def need(p,*args):
    if not p:raise ValueError(args)

def check(z):
    E=z['edges'];n=z['n']
    h=bytearray(int(c) for c in z['base'])
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(E):
        adj[a].append(i);adj[b].append(i)
    stars=[tuple(t) for t in adj]
    need(len(h)==len(E) and all(1<=x<=3 for x in h))
    need(all(h[a]^h[b]^h[c]==0 for a,b,c in stars))
    seen=set(z['black'])
    for k,m in z['deletions']:
        need(0<=k<len(h) and k not in seen)
        seen.add(k);v=h.copy()
        for i,x in m:
            need(0<=i<len(v) and 0<=x<=3)
            v[i]=x
        need(v.count(0)==1 and v[k]==0)
        need(all(v[a]^v[b]^v[c]==0 for a,b,c in stars),'bad flow',k)
    need(seen==set(range(len(h))))
    return n,E

def main():
    with gzip.open('certificates/six_trees.json.gz') as f:d=json.load(f)
    rows={r[0]:r[-1]for r in d['sizes_and_digests']}
    B=Path('tmp')/('six_check.exe' if sys.platform=='win32' else 'six_check')
    lines=[];total=0
    for key,z in d['examples'].items():
        need(sha256(json.dumps(z,separators=(',',':')).encode('ascii')).hexdigest()==rows[key])
        n,E=check(z)
        print('full flow replay',key,n,len(z['deletions']),flush=True)
        lines.append(' '.join([key,str(n)]+[str(v) for e in E for v in e])+'\n')
        total+=len(z['deletions'])
    need(len(lines)==7)
    print('total white deletion witnesses',total,flush=True)
    subprocess.run([B],input=''.join(lines).encode('ascii'),check=True)

if __name__=='__main__':main()
