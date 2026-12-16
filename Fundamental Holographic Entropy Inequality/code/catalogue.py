"""Pin the proof definitions, identify denominators and export a reproducible batch.
From the root run python code/catalogue.py. Needs zstandard and the sparse checkout.
This checks data identity only. It does not trust maps or ranks supplied by a catalogue.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter, defaultdict
from math import gcd,lcm
import json, zstandard, subprocess

COMMIT="695490ac7799b6e1affe47dc0d9da7b81e8890e8"
HEC=Path("sources/hec")
OUT=Path("records")
def digest(prefix, data):
    return sha256(prefix + b'\0' + data).hexdigest()

def canon(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()

def inventory(n=6,with_program=False):
    assert subprocess.check_output(["git","-C",str(HEC),"rev-parse","HEAD"]).decode().strip()==COMMIT
    path=HEC/"data"/f"n={n}"
    rows=json.loads((path/"facets.json").read_bytes())
    by_row={tuple(v):i for i,v in enumerate(rows)}
    assert len(rows)==len(by_row)
    del rows
    index=json.loads((path/"inequalities.json").read_bytes())['entries']
    ids={}
    for e in index:
        v=tuple(map(int,e['coefficients']))
        assert e['n']==n and gcd(*v)==1 and len(v)==2**n-1 and len(e['proof_ids'])==1
        ids[e['id']]=(by_row.pop(v),e['proof_ids'][0])
    del index
    assert not by_row
    by_shard=defaultdict(list)
    for e in json.loads((path/"proofs.json").read_bytes())['entries']:
        by_shard[e['shard']].append(e)
    zd=zstandard.ZstdDecompressor()
    for shard,items in sorted(by_shard.items()):
        data=(path/"proof-shards"/(shard+".proofpack")).read_bytes()
        assert sha256(data).hexdigest()==shard
        offset=0
        for e in sorted(items,key=lambda r:r['offset']):
            assert e['offset']==offset
            raw=zd.decompress(data[offset:offset+e['bytes']])
            offset+=e['bytes']
            obj=json.loads(raw)
            assert digest(b'hec-count-proof',raw)==e['proof_id'] and raw==canon(obj)
            q=obj['inequality']
            assert digest(b'hec-inequality',canon(q))==e['inequality_id']
            row,pid=ids.pop(e['inequality_id'])
            assert pid==e['proof_id']
            v=list(map(int,q['coefficients']))
            a=[c for c in v if c>0]
            b=[-c for c in v if c<0]
            scale=int(obj["clearing_scale"]["value"])
            assert not obj["clearing_scale"]["minimal"]
            d=lcm(*a) if len(set(a))>1 else 1
            assert scale%d==0
            record=dict(row=row,n=n,vector=v,proof_id=pid,inequality_id=e['inequality_id'],
                       kind=obj['function']['seed']['kind'],scale=scale,seed_scale=scale//d,
                       left=len(a),right=len(b),left_mass=sum(a),right_mass=sum(b))
            yield (record,obj['function']['seed']) if with_program else record
        assert offset==len(data)
    assert not ids

def key(e):
    return (e['left'], e['left']+e['right'],e['left_mass']+e['right_mass'],e['row'])

def main():
    OUT.mkdir(exist_ok=True)
    info={}
    for n in (5,6):
        allrows=sorted(inventory(n),key=key)
        if n==6:
            with open("tmp/all6.jsonl","w") as fh:
                for r in allrows: fh.write(json.dumps(r,separators=(',',':'))+'\n')
        st={'rows':len(allrows)}
        for attr in ['kind','scale','seed_scale','left']:
            st[attr]=dict(sorted(Counter(e[attr] for e in allrows).items()))
        st['nonunit_clearing']=sum(e['scale']>1 for e in allrows)
        st['nonunit_seed']=sum(e['seed_scale']>1 for e in allrows)
        st['nonunit_seed_by_left']=dict(sorted(Counter(e['left'] for e in allrows if e['seed_scale']>1).items()))
        print(n,st,flush=True)
        info[n]=st
        if n==6:
            for tag,ls in [('first',[e for e in allrows if e['scale']>1][:24]),
                           ('nonunit',[e for e in allrows if e['seed_scale']>1])]:
                print(tag,[(u['row'],u['scale'],u['seed_scale'],u['left'],u['right'],u['left_mass']) for u in ls[:24]])
                (OUT/f'{tag}.json').write_text(json.dumps(ls,indent=1)+'\n')
        else:
            (OUT/'five.json').write_text(json.dumps(allrows,indent=1)+'\n')
    (OUT/"catalogue.json").write_text(json.dumps(dict(commit=COMMIT,summary=info),indent=2)+'\n')

if __name__=="__main__":
    main()
