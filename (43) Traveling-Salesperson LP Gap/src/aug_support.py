"""Validate the optional AUGMENT support files before enumerating weights.
The labelled count is computed independently of the graph-construction rules.
"""
from sparse_run import command
from pathlib import Path
import subprocess,math,argparse,shutil
from cover import labelled,require

def split(n,k):
    stem=f'{k}_{n}'
    path=Path(f'.work/quick_{stem}.g6')
    main=Path(f'.work/quick_main_{stem}.g6')
    extra=Path(f'.work/quick_extra_{stem}.g6')
    empty=Path(f'.work/quick_empty_{stem}.txt')
    subprocess.run(command('cover',n,k,'-split',path,extra),check=True)
    omit=set(extra.read_bytes().splitlines())
    with path.open('rb') as f,main.open('wb') as g:
        for line in f:
            if line.strip() not in omit:g.write(line)
    empty.write_bytes(b'')
    raw=subprocess.check_output(command('cover',n,k,main,empty,extra),text=True)
    header,*terms=raw.splitlines();print('CANDIDATES',header,flush=True)
    count=0
    for line in terms:
        token,a,b=line.split()
        require(token=='aut' and math.factorial(n)%int(a)==0)
        count+=math.factorial(n)//int(a)*int(b)
    expected=labelled(n,k)
    print('LABELLED',n,k,'covered',count,'expected',expected,'missing',expected-count,flush=True)
    require(count==expected,n,k,count,expected)
    return main,extra

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('k',type=int)
    p.add_argument('n',nargs='+',type=int)
    p.add_argument('--vertices',action='store_true')
    p.add_argument('--stage',action='store_true',help='copy a completed set for use by all checkers')
    args=p.parse_args()
    for n in args.n:
        main,extra=split(n,args.k)
        stem=f'{args.k}_{n}'
        x=Path(f'.work/quick_{stem}.txt')
        if args.vertices:
            subprocess.run(command('dd',n,args.k,main,x),check=True)
        if args.stage:
            dest=Path('data/augmented');dest.mkdir(exist_ok=True)
            for src,target in [(x,f'{stem}.txt'),(extra,f'extra_{stem}.g6'),
                               (Path(f'.work/quick_{stem}.g6'),f'all_{stem}.g6'),(main,f'{stem}.g6')]:
                shutil.copyfile(src,dest/target)
