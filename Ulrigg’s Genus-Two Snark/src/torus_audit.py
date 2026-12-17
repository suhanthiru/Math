"""Read-only validation of the two torus traversals and their recorded scope.

The primary record is a completed traversal.  The independent order-20
file is a checkpoint, NOT a coverage certificate.  --snapshot only packs
pre-existing local shard records; it never executes either generator.
"""
import argparse
import hashlib
import json

import triang
from run import ROOT, OUT, BIN, check

PREFIX = 481
PRIMARY = '074530d96789da01456ffd39a0c9e3aabee71e976dde7ad00263ba4ed5633320'
AUDIT = 'bb1a4d8bcaecb238bd7a3f32a360c4c6df37bb69e8e570ff3451581bbd66024f'
PARTIAL = OUT / 'independent20.partial.json'


def identity(name):
    count, stamp = (512, PRIMARY) if name == 'triang' else (509, AUDIT)
    config = dict(name=name, n=20, threshold=12, jobs=count, mode=24)
    files = [name + '.rs'] + (['rainbow.rs'] if name == 'triang' else [])
    payload = json.dumps(config).encode() + triang.seeds()
    payload += b''.join((ROOT/'src'/f).read_bytes() for f in files)
    check(hashlib.sha256(payload).hexdigest() == stamp, 'unexpected torus source, seed, or options')
    return config, stamp


def snapshot():
    for name in ('triang', 'independent'):
        cfg, stamp = identity(name)
        base = BIN / (name + '20-' + stamp)
        limit = cfg['jobs'] if name == 'triang' else PREFIX
        rows = [json.loads((base/f'{i}.json').read_bytes()) for i in range(limit)]
        if name == 'triang':
            check(rows == json.loads(triang.filename(name,20).read_bytes())['rows'])
        else:
            rec = dict(**cfg, stamp=stamp, complete=False, rows=rows)
            if PARTIAL.exists():
                check(rec == json.loads(PARTIAL.read_bytes()))
            else:
                with PARTIAL.open('x', encoding='ascii') as f:
                    json.dump(rec, f, indent=1)
                    f.write('\n')


def read(name):
    cfg, stamp = identity(name)
    main = name == 'triang'
    path = triang.filename(name, 20) if main else PARTIAL
    d = json.loads(path.read_bytes())
    check(all(d[k] == v for k, v in cfg.items()))
    stop = cfg['jobs'] if main else PREFIX
    check([row['index'] for row in d['rows']] == list(range(stop)))
    if not main:
        check(d['complete'] is False and d['stamp'] == stamp and stop < cfg['jobs'])
    return d


def check_records():
    """Recompute the sums independently of triang.summarize/validate."""
    docs = [read(k) for k in ('triang', 'independent')]
    totals = []
    for doc in docs:
        rows = doc['rows']
        n, t, jobs = (doc[k] for k in ('n','threshold','jobs'))
        p = rows[0]['prefixes']
        check(p >= jobs and all(r['prefixes'] == p for r in rows))
        # Check the partition of [0,p). Assignment order is fixed by each engine.
        residues = [0]*jobs
        for i in range(p):
            residues[i % jobs] += 1
        check(sum(residues) == p and min(residues) > 0 and max(residues)-min(residues) <= 1)
        counts = [0]*(n-6)
        hist = [0]*len(rows[0]['hist'])
        stats = dict.fromkeys(triang.KEYS,0)
        sig = [[0,0],[0,0]]
        for row in rows:
            for seq in ('min5','hist','sig'):
                check(len(row[seq]) == len(rows[0][seq]))
            check(len(row['min5']) == n-6 and len(row['sig']) == 2)
            check(all(type(x) is int and x>=0 for x in row['hist']+row['min5']))
            a,b = row['min5'][-2:]
            s = row['stats']
            check(set(s)==set(stats) and all(type(x) is int and x>=0 for x in s.values()))
            check(s['hits']==0 and s['covered']==a+b and s['trials']==3*n*b)
            check(s['pairs']<=s['trials'] and s['wheels']%5==0 and s['wheels']<=5*(n-1)*a)
            check(sum(row['hist']) == b and not any(row['hist'][n+1:]))
            for j,x in enumerate(row['min5']):
                if j+7<t:
                    check(x==triang.PUBLISHED[j+7])
                    counts[j]=x
                else:
                    counts[j]+=x
            for j,x in enumerate(row['hist']):
                hist[j]+=x
            for k,x in s.items():
                stats[k]+=x
            for j,(x,y) in enumerate(row['sig']):
                check(0<=min(x,y)<=max(x,y)<2**64)
                sig[j][0]=(sig[j][0]+x)%(2**64)
                sig[j][1]^=y
        z = dict(prefixes=p,min5=counts,hist=hist,stats=stats,sig=sig)
        if doc['name']=='triang':
            check(doc['sum']==z and len(rows)==jobs and p==97236)
            check(all(counts[k-7]==v for k,v in triang.PUBLISHED.items()))
            check(counts[-3:]==[12164819,49425474,200159055])
            check((stats['trials'],stats['wheels'],stats['pairs'])==
                  (12009543300,2211819385,22627678))
        totals.append(z)
        print(doc['name'], f'{len(rows)}/{jobs}', 'prefixes',p,'maps',counts[-1],
              'hits',stats['hits'],flush=True)
    full, partial = totals
    for k in ('min5','hist'):
        check(all(x>=y for x,y in zip(full[k], partial[k])))
    for k in ('covered','trials','pairs','wheels'):
        check(full['stats'][k]>=partial['stats'][k])
    return totals


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--snapshot',action='store_true')
    a=ap.parse_args()
    if a.snapshot:
        snapshot()
    check_records()
