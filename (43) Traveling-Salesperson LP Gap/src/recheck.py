"""Re-enumerate all positive vertices without the spanning-tree coordinates."""
from pathlib import Path
from cover import paths
import os,sys,subprocess,argparse

def run(k,orders):
    for n in orders or range(k+3,2*k+1):
        G,F,_,_=paths(n,k)
        prog='.work/circuits'+('.exe' if os.name=='nt' else '')
        line=subprocess.check_output([prog,str(n),str(k),G,F],text=True).strip()
        if not line.startswith('CIRCUITS_OK '):raise RuntimeError(line)
        print(line,flush=True)
if __name__=='__main__':
    t=argparse.ArgumentParser()
    t.add_argument('k',nargs='+',type=int)
    t.add_argument('--n',nargs='+',type=int)
    a=t.parse_args()
    for k in a.k:run(k,a.n)
