"""Record and verify one incompatible pair of forms per surviving placement.
Run with --replay for a fresh table, or use the files bound to jordan.json.
"""
from jordanproof import *
from itertools import combinations
outproof=ROOT/'proofs'/'conflicts.tsv'
def checkone(z,j,x,u,a,S,low,bank,stats):
    h,U,f,t,v=z
    S^=1<<x
    n=[(p&S).bit_count()for p in active]
    cand={}
    for size,e,r in low:
        b=dot(r,a)+2*dot(r,u)+4*e
        assert size==n[r]
        vals=dict(bank[r,b,2])
        if size==3: vals.update(bank[r,b,3])
        assert vals
        cand[r]=vals
    for y,w in sorted(combinations(cand,2),key=lambda t:len(cand[t[0]])*len(cand[t[1]])):
        def match():
            for p,m in cand[y].items():
                for q,k in cand[w].items():
                    if compat(p,q)and mrank(m^k)<=n[y^w]:return True
            return False
        if not match():
            return y,w,len(cand[y]),len(cand[w])
    raise AssertionError('pair required')
def solve(path,i,j,z,plans,ref,lines,manifest):
    val,banks=read(path,i,j,z,ref);mins=val['mins']
    assert val['sha']==manifest['sha'] and mins==manifest['mins']
    good={(e,b,r):sum(mask[r][q]for q in range(4)if mins[r][q+4*b]<=e)for r in IDX for e in (2,3)for b in (0,1)}
    stats=Counter()
    for S,x,low,forbid in plans:
        m=-1
        for w in low:
            m&=good[w]
            if not m:break
        if not m:continue
        stats['rankcases']+=m.bit_count();m&=~forbid
        if not m:continue
        stats['placements']+=1;stats['flags']+=m.bit_count()
        for p in bits(m):
            y,w,d,e=checkone(z,j,x,p>>4,p&15,S,low,banks,stats)
            lines.append([i,j,S,x,p>>4,p&15,y,w,d,e])
            stats['paircut']+=1
    assert stats['paircut']==stats['flags']==manifest['stats'].get('flags',0)
def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--collect',action='store_true')
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    ref=json.loads((ROOT/'proofs'/'stars.json').read_text())
    jm=json.loads(proof.read_text())
    plans=placements()
    with TemporaryDirectory(dir=ROOT,prefix='conflict_')as td:
        path=Path(td)if a.replay else ROOT
        if a.replay:
            exe=path/('jordan.exe'if os.name=='nt'else'jordan')
            subprocess.run(['rustc','-Awarnings','--edition=2021','-C','target-cpu=native','-O',str(ROOT/'jordan.rs'),'-o',str(exe)],check=True,cwd=path)
            subprocess.run([str(exe),*map(str,IDS)],check=True,cwd=path,stdout=subprocess.DEVNULL)
        lines=[]
        for i in IDS:
            z=geom(i)
            for j in range(5):solve(path,i,j,z,plans,ref,lines,jm[str(i)][j])
        assert len(lines)==len({tuple(r[:6])for r in lines})==1000
        data='slot group set x u alpha r s roots_r roots_s'.replace(' ','\t')+'\n'
        data+=''.join('\t'.join(map(str,r))+'\n'for r in lines)
        if a.collect:outproof.write_bytes(data.encode('ascii'))
        assert outproof.read_bytes()==data.encode('ascii')
        print(len(lines),'incompatible pairs. Total root pairs tested',sum(r[-2]*r[-1] for r in lines))
if __name__=='__main__':main()
