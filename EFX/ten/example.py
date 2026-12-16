"""Check the physical example on page 18. No search solver or certificate needed."""
import argparse,sys,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from allocate import Instance, parse, verify_original, need, signal

rows=json.loads((HERE/'example.json').read_text())
old=[[8,9],[7],[4,5,6],[1,2,3]]
complete=[[8,9],[0,6],[1,2,3,4,5],[7]]
names='psab'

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
    need(v==[1200,1260,1740,1320] and d==[120,660,600,1200],'example')
    verify_original(parse(rows),complete)
    print('Solution',v,d,e)
    x=[sum(1<<g for g in bundle) for bundle in old]
    ins=Instance(parse(rows),args.directory)
    w=ins.start()
    print('Initial bundles',list(map(signal,w)))
    need(w==[512,128,64,8],'starting singletons')
    for i,h in ((0,8),(2,5),(2,4),(3,2),(3,1)):
        y,kind=ins.step(w)
        expected=w.copy()
        expected[i]+=1<<h
        need(kind=='path' and y==expected and ins.accepts(y),'unexpected path step')
        w=y
    need(w==x,'wrong state')
    print('Five path steps lead to the stated old allocation.')
    need(ins.accepts(x) and ins.improve_path(x) is None,'premature exchange')
    links=ins.incoming(x)
    need(links==[[(1,0,768)],[(3,0,128)],[(1,1,64)],[(2,1,12)]],'wrong labelled cycle')
    print('Claims and ordinary edges confirmed after perturbation.')
    if args.lookup:
        y,why=ins.step(x)
        need(why=='T1332s012x' and ins.accepts(y) and
             (sum(y)==1023 or ins.value(y)>ins.value(x)),'bad certificate move')
        tr=[]
        out=ins.solve(trace=tr)
        need(tr[6]==(why,y),'normal run missed the tested exchange')
        verify_original(parse(rows),out)
        print('First exchange from the file',why,list(map(signal,y)))
        print('Answer from scratch',out)
if __name__=='__main__':main()
