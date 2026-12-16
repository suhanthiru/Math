"""Revalidate a completed prefix of a negative run and append the missing blocks."""
from run import *
import expand
import audit

def resume_parent(n,tag,jobs):
    table=OUT/f'{tag}{n+2}.tsv'
    if tag=='squares':
        check(not (OUT/f'{tag}{n+2}.hits').read_bytes())
        fn=expand.part
        labels=expand.labels
    else:
        fn=audit.one
        labels=['parents','eligible_edges','colorings','marks','partial_permutations','hits']
    path=catalog(n)
    expected={p:h for h,p in map(str.split,(DATA/'sha256.txt').read_text().splitlines())}
    with path.open('rb') as f:
        check(hashlib.file_digest(f,'sha256').hexdigest()==expected[path.name])
    before=time.time()
    agg=[0]*len(labels)
    with source(path) as f:
        stream=chunks(f,4*1024**2)
        previous=table.read_bytes()
        check(previous.endswith(b'\n'),'torn last record')
        lines=previous.decode().splitlines()
        check(lines[0].split()==['block','sha256']+labels)
        for k,line in enumerate(lines[1:]):
            raw=next(stream)
            i,h,*values=line.split()
            nums=list(map(int,values))
            check(int(i)==k and h==hashlib.sha256(raw).hexdigest() and len(nums)==len(labels))
            check(nums[-1]==0 and nums[0]==raw.count(b'\n'))
            agg=[a+b for a,b in zip(agg,nums)]
        print(tag,'verified',len(lines)-1,agg,flush=True)
        with table.open('a',encoding='utf-8',newline='\n') as out:
            for k,(h,nums,*hits) in enumerate(ordered(fn,stream,jobs),len(lines)-1):
                check(not any(hits) and nums[-1]==0)
                agg=[a+b for a,b in zip(agg,nums)]
                out.write('\t'.join(map(str,[k,h]+nums))+'\n')
                out.flush()
                if (k+1)%250==0:
                    print(tag,k+1,agg,round(time.time()-before,2),flush=True)
    check(agg[0]==SIZES[n] and (tag!='squares' or agg[1]==3*n*SIZES[n]))
    (OUT/f'{tag}{n+2}.json').write_text(json.dumps(dict(zip(labels,agg)),indent=2)+'\n')
    print(tag,n+2,agg,round(time.time()-before,2),'s',flush=True)

def resume_solve(n,jobs):
    before=time.time()
    total=nodes=0
    path=survivor(n)
    info=json.loads((OUT/f'screen{n}.json').read_text())
    check(hashlib.sha256(path.read_bytes()).hexdigest()==info['output_sha256'])
    log=OUT/f'rot{n}.log'
    previous=log.read_bytes()
    check(previous.endswith(b'\n'),'torn last record')
    records=previous.splitlines()
    def confirm(pair):
        raw,p=pair
        nums=list(map(int,re.findall(rb': (\d+)',p)))
        marks=sum(int(line.split()[1],16).bit_count() for line in raw.splitlines())
        check(p.startswith(f'# ({n}, 1, 0, 1) Totals'.encode()))
        check(len(nums)==6 and nums[:-1]==[marks,marks,0,0,0])
        return marks,nums[-1]
    with path.open('rb') as f:
        stream=chunks(f,16384)
        for p in records:
            m,k=confirm((next(stream),p))
            total+=m; nodes+=k
        print('verified',len(records),total,nodes,flush=True)
        with log.open('ab') as out:
            for raw,p in ordered(lambda b:(b,solve_chunk(b)),stream,jobs):
                m,k=confirm((raw,p))
                total+=m; nodes+=k
                out.write(p)
                out.flush()
    check(total==info['kept'])
    stats=dict(n=n,solved=total,positive=0,nodes=nodes)
    (OUT/f'solve{n}.json').write_text(json.dumps(stats,indent=2)+'\n')
    print('solve',n,stats,round(time.time()-before,2),'s',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('task',choices=['audit','squares','solve'])
    ap.add_argument('order',type=int,help='parent order for audit/squares, actual order for solve')
    ap.add_argument('-j',type=int,default=2)
    a=ap.parse_args()
    if a.task=='solve':resume_solve(a.order,a.j)
    else:resume_parent(a.order,a.task,a.j)
