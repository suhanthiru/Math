"""Check the physical example on page 16. No search solver or certificate needed."""
import argparse,sys,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import Instance, parse, verify_original, need, signal

rows=[
    [1200,1140,0,0,0,0,0,660,660,120],
    [0,400,400,400,570,570,0,0,0,120],
    [1320,0,0,0,400,400,400,0,0,120],
    [0,0,0,0,0,0,0,600,600,120],
]
old=[[0],[1,2,3],[4,5,6],[7,8]]
complete=[[1,9],[2,3,4,5,6],[0],[7,8]]
names='sabp'

def analyze(y):
    values=[];bounds=[];arcs=[]
    for i,row in enumerate(rows):
        own=sum(row[g] for g in y[i])
        others=[sum(row[g] for g in b if g!=h)
                for j,b in enumerate(y) if i!=j for h in b]
        values.append(own)
        bounds.append(max(others))
        need(own>=max(others),'physical deletion')
        arcs += [(names[i],names[j]) for j,b in enumerate(y) if sum(row[g] for g in b)>own]
    return values,bounds,arcs

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--lookup',action='store_true',help='Also find an exchange from the checked file')
    a.add_argument('--directory',type=Path,default=HERE/'certified')
    args=a.parse_args()
    u,t,e=analyze(old)
    need(u==[1200]*4 and e==[('s','p'),('b','s')],'old state')
    print('Old',u,t,e)
    v,d,e=analyze(complete)
    need(v==[1260,1940,1320,1200] and d==[660,400,1200,120],'example')
    verify_original(parse(rows),complete)
    print('Solution',v,d,e)
    priority=[3,1,0,2]
    x=[sum(1<<g for g in old[i]) for i in priority]
    ins=Instance(parse([rows[i] for i in priority]),args.directory)
    need(ins.accepts(x) and ins.improve_path(x) is None,'premature exchange')
    links=ins.incoming(x)
    need(links==[[(2,0,384)],[(2,512,2)],[(3,0,1)],[(1,512,48)]],'wrong labelled cycle')
    print('Claims and ordinary edges confirmed after perturbation.')
    if args.lookup:
        y,why=ins.step(x)
        need(why=='T1332s012x' and ins.accepts(y) and
             (sum(y)==1023 or ins.value(y)>ins.value(x)),'bad certificate move')
        tr=[]
        out=ins.solve(seed=x,trace=tr)
        print('First exchange',why,[signal(y[priority.index(i)]) for i in range(4)])
        print('Answer in example order',[out[priority.index(i)] for i in range(4)])
if __name__=='__main__':main()
