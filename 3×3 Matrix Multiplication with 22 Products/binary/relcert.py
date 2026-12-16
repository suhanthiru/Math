"""Reconstruct every dependent extension of the 19-product line optima.

By default compile and replay the Gray-code route. Add --both to run
the independent Python kernel route too. The inputs are bound to the
line-level proofs, which are replayed separately by replay.py.
"""
import argparse,json,os,re,subprocess,tempfile
from pathlib import Path
from replay import digest,lines,read
ROOT=Path(__file__).resolve().parent
LABEL={
 482:(84,162,480,[3726,3726],[648,648],[0,0],[888,888],864),
 483:(160,316,2761,[6977,6821],[973,817],[207,121],[11628,5348],8998),
 481:(20,1053,5832,[23787,24867],[3780,4860],[0,432],[22680,18444],19478),
}
def main():
    if not __debug__:raise RuntimeError('enable assertions')
    parser=argparse.ArgumentParser()
    parser.add_argument('--both',action='store_true')
    parser.add_argument('--collect',action='store_true')
    args=parser.parse_args()
    dst=ROOT/'proofs'/'relations.json'
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='relcheck_')as w:
        d=Path(w)
        exe=d/('relation.exe' if os.name=='nt' else 'relation')
        subprocess.run(['rustc','--edition','2021','-Awarnings','-O','-C','target-cpu=native',
                         str(ROOT/'relation.rs'),'-o',str(exe)],cwd=d,check=True)
        cmd=[str(exe),'hits.bin'];records={}
        for l,(q,seeds,r2,total,extras,large,matches,unique)in LABEL.items():
            path=ROOT/f'projected{l}.txt'
            data=lines(path)
            assert len(data)==seeds and digest(data)==read(f'c{l}')['projected_sha256']
            assert all(len(s.split())==57 for s in data)
            cmd.extend([str(q),str(path)])
            records[str(l)]=dict(input=digest(data),q=q,seeds=seeds,rank2=r2,total=total,
                               extras=extras,large=large,matches=matches,lifts=matches,hits=[0,0])
        logs=subprocess.check_output(cmd,cwd=d,text=True).strip().splitlines()
        assert len(logs)==len(LABEL) and (d/'hits.bin').read_bytes()==b''
        for label,line in zip(LABEL,logs):
            r=records[str(label)]
            assert line==("line 1 {q} Stats {{ seeds: {seeds}, rank2: {rank2}, total: {total}, "+
                          "extras: {extras}, large: {large}, matches: {matches}, lifts: {lifts}, hits: {hits} }}").format(**r)
            print(line,flush=True)
        if args.both:
            import relation
            for label in LABEL:
                cnt,num=relation.run(label,ROOT/f'projected{label}.txt')
                r=records[str(label)]
                assert num==LABEL[label][-1]
                assert(cnt['seeds'],cnt['rank2'])==(r['seeds'],r['rank2'])
                for k in ('total','extras','large','matches'):
                    assert [cnt[h,k]for h in (1,2)]==r[k]
        assert sum(sum(r['lifts'])for r in records.values())==59876
        if args.collect:
            dst.write_text(json.dumps(records,indent=2)+'\n',encoding='ascii')
        else:
            assert records==json.loads(dst.read_text())
        print('All 59,876 point lifts checked, no restoration.')
if __name__=='__main__':main()
