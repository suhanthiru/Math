"""Reconstruct the original named top-pair regions and run one exact
end-to-end example per name. This is a regression test. Universal coverage
comes from the exchange proof, which never fixes the top pairs.
"""
import argparse, hashlib, sys, json
from collections import Counter
from itertools import permutations, combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import allocate, need
G = range(10)
N = range(4)

def names():
    for rest in combinations_with_replacement(permutations(G,2),3):
        pairs = ((0,1),)+rest
        heads = len(set(x for x,y in pairs))
        if heads==4:
            category='distinct'
        elif len({g for pair in pairs for g in pair})==7:
            category='paired'
        else:
            category='remaining'
        yield pairs,category,heads

def row(i,p):
    x,y=p
    pool = [g for g in G if g not in p]
    key = hashlib.sha256(bytes([i,x,y])).digest()
    if i:
        pool.sort(key=lambda g:key[1+g])
    order = [x,y]+pool
    if i==0:
        ranked=[80,62,49,45,43,36,31,22,15,12]
    elif key[0]%4==0:
        ranked=[3100,711,203,182,155,115,49,21,16,5]
    elif key[0]%4==1:
        ranked=[101,100,98,97,96,95,94,93,92,90]
    elif key[0]%4==2:
        ranked=[100,90,79,40,23,19,12,7,6,4]
    else:
        ranked=sorted({1+10*h+key[11+h]%10 for h in G},reverse=True)
    ret = [ranked[order.index(g)] for g in G]
    need(sorted(G,key=ret.__getitem__,reverse=True)==order,'wrong rankings')
    return ret

def exercise(folder,mode):
    count=Counter()
    classes=Counter()
    tested=Counter()
    actions=Counter()
    sha=hashlib.sha256()
    longest=0
    for pairs,c,h in names():
        count[c]+=1
        classes[h]+=1
        if mode=='census' or (c=='distinct' and mode!='all'):
            continue
        data=[row(i,p) for i,p in enumerate(pairs)]
        log=[]
        out=allocate(data,log,folder)
        need(sorted(sum(out,[]))==list(G),'physical partition')
        for i,values in enumerate(data):
            own=sum(map(values.__getitem__,out[i]))
            for b in out:
                for g in b:
                    need(own >= sum(values[q] for q in b if q!=g),'bad physical EFX0 test')
        for reason,x in log[1:]:
            actions[reason]+=1
        longest=max(longest,len(log)-1)
        sha.update((json.dumps([pairs,data,out],separators=(',',':'))+'\n').encode())
        tested[c]+=1
        if sum(tested.values())%10000==0:
            print('checked',dict(tested),flush=True)
    need(count=={'distinct':61236,'remaining':57624,'paired':6720},'bad region census')
    need(classes=={1:165,2:8775,3:55404,4:61236},'bad first-choice multiplicities')
    need(classes[3]-count['paired']==48684,'wrong 2,1,1 subfamily')
    print('Remaining 2,1,1 names',classes[3]-count['paired'],'other remaining names',classes[1]+classes[2])
    print('Canonical names',dict(count),'by count of distinct first goods',dict(classes))
    if mode!='census':
        need(tested=={k:v for k,v in count.items() if k!='distinct' or mode=='all'},'missing example')
        print('Checked representatives',dict(tested),'deletions',40*sum(tested.values()))
        print('Actions',dict(actions),'longest',longest,'transcript SHA-256',sha.hexdigest())
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--mode',choices=['census','shared','all'],default='shared')
    a.add_argument('--directory',type=Path,default=HERE/'certified')
    p=a.parse_args()
    exercise(p.directory,p.mode)
