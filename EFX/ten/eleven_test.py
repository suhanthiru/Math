"""Test one exact representative per 2,1,1 ranking name using only 11 proof files.

This is a regression test, independent of Theorem 21's universal argument.
"""
from pathlib import Path
import argparse,sys,hashlib,json,shutil,tempfile
from collections import Counter

BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE))
from regions import names,row
from singleton import construct,inventory
from allocate import N,need

def run(folder,limit):
    classes,actions=Counter(),Counter()
    longest=0
    transcript=hashlib.sha256()
    for pairs,c,h in names():
        if h!=3:continue
        if limit and sum(classes.values())>=limit:break
        matrix=[row(i,p) for i,p in enumerate(pairs)]
        steps=[]
        y=construct(matrix,folder,steps)
        need(sorted(sum(y,[]))==list(range(10)),'partition failed')
        for i,v in enumerate(matrix):
            own=sum(v[e] for e in y[i])
            for block in y:
                for g in block:
                    need(own>=sum(v[e] for e in block if e!=g),'deletion failed')
        classes[c]+=1
        actions.update(t for t,x in steps[1:])
        longest=max(longest,len(steps)-1)
        transcript.update((json.dumps([pairs,matrix,y],separators=(',',':'))+'\n').encode())
        if sum(classes.values())%5000==0:print(dict(classes),flush=True)
    if not limit:need(classes=={'remaining':48684,'paired':6720},'incomplete inventory')
    print('Checked using only 11 certificate files',dict(classes))
    print('Steps',dict(actions),'total',sum(actions.values()),'longest',longest)
    print('Physical tests',40*sum(classes.values()),'transcript SHA-256',transcript.hexdigest())

if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--limit',type=int,help='illustration only')
    args.add_argument('--directory',type=Path,default=BASE/'certified')
    a=args.parse_args()
    local=BASE/'local'
    local.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='eleven-',dir=local) as temp:
        path=Path(temp)
        for k in inventory():
            if '1' not in k[1:5]:
                name=k+'.json.gz'
                shutil.copyfile(a.directory/name,path/name)
        need(len(list(path.iterdir()))==11,'file inventory')
        run(path,a.limit)
    print('PASS representatives' if not a.limit else 'PASS control')
