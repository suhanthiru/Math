"""Working sets for 8-slot discovery, ordered by the 7-host slack."""
from pathlib import Path
import numpy as np
import sys
def run(name,count):
    base=Path('../variations')/name
    z=np.load(str(base)+'-base.npz')
    h,n,d=z['h'],z['n'],z['d']
    t=np.max(n/d)
    slack=t*d-n
    a=np.load(str(base)+'.npz')
    act={int(g):v for g,v in zip(a['h'],a['alpha']) if v>1.e-12}
    v=np.array([act.get(int(g),0.) for g in h])
    k=np.argsort(slack)
    print('t, max active slack',t,slack[v>0].max())
    print('counts',[(q,int((slack<=q*1.e-6).sum())) for q in [0.001,10,50,100,200,500,1000,2000,4000,10000,20000,50000,100000]])
    print('selected',count,'last',slack[k[count-1]],'active',len(act),flush=True)
    k=k[:count]
    out=str(name)+'-'+str(count)
    np.savez(out+'.npz',h=h[k],index=k,n=n[k],d=d[k],t=t,y=v[k],slack=slack[k])
    with open(out+'.txt','w') as f:
        for g in h[k]:print(int(g),file=f)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
