"""Pack explicit moves and permutations as constants in the Lean checker."""
from pathlib import Path
import json,itertools,argparse

def pack(items,width):
    z=0
    for i,v in enumerate(items):
        if not (0<=v<1<<width):raise ValueError((i,v,width))
        z+=v<<(width*i)
    return z

def wit(w):
    i,rev,p,r,s,h=w
    return i+(rev<<8)+(pack(p+r+s,2)<<9)+(pack(sum(h,[]),2)<<27)

def row(replies):
    if len(replies)!=25:raise ValueError()
    return pack([pack(k,6)+(wit(u)<<18)+(wit(v)<<72) for k,u,v in replies],128)

def generate(data):
    N=pack([pack(a+b,6) for a,b,R in data],36)
    rows=',\n'.join('  '+hex(row(R)) for a,b,R in data)
    source=Path('lean/Game.template').read_text(encoding='utf8')
    return source.replace('@SIZE@',str(len(data))).replace('@STATES@',hex(N)).replace('@RESPONSES@',rows)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--source',default='cert/compact3.json')
    args=p.parse_args()
    data=json.loads(Path(args.source).read_text())
    Path('lean/Game.lean').write_text(generate(data),encoding='utf8',newline='\n')
    print('EXPORTED',len(data),'states',len(data)*25,'transitions')
