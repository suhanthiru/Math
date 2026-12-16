"""Check the replacement certificates for every nonintegral catalogue seed."""
import json,sys,gzip
from pathlib import Path
from boxcheck import data,choice
from verify import unpack,require
def main(partial=False):
    R=json.loads(Path('records/nonunit.json').read_bytes())
    expect={int(x['row']) for x in R}
    require(len(R)==len(expect)==44,'expected exactly 44 replacement seeds')
    stats={}
    for r in sorted(R,key=lambda u:u['row']):
        i=r['row']
        q=r['vector']
        path=Path(f'certificates/six/{i}.bits.gz')
        if not path.exists() and partial:continue
        s,g=choice(q,'real')
        T,st=data(q,path,s,g)
        require(len(q)==63 and r['seed_scale']>1,'record')
        stats[i]=st
        print(i,st['points'],st['edges'],st['outputs'],flush=True)
    print('checked',len(stats),'points',sum(a['points'] for a in stats.values()),
          'edges',sum(a['edges'] for a in stats.values()),flush=True)
    print('outstanding',sorted(expect-set(stats)),flush=True)
    if partial:return
    require(set(stats)==expect,'incomplete')
    if Path('records/audit6.json.gz').is_file():
        source=json.loads(gzip.decompress(Path('records/audit6.json.gz').read_bytes()))
        require(set(source['exceptions'])==expect,'exception set')
        base={i:(u,e) for i,z,u,e,c in source['rows']}
        require(len(base)==88117 and set(base)|expect==set(range(88161)),'catalogue range')
        print('combined',len(base)+len(stats),'points',sum(u for u,e in base.values())+sum(a['points'] for a in stats.values()),'edges',sum(e for u,e in base.values())+sum(a['edges'] for a in stats.values()),flush=True)
    return stats
if __name__=='__main__':main('--partial' in sys.argv)
