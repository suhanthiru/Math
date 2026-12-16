"""Turn a saved solver state into a standalone witness. Run exact.py afterward."""
import sys
from edge import *
from hashlib import sha256
def main():
    name=sys.argv[1]
    data=sys.argv[2] if len(sys.argv)>2 else 'small'
    tmp=BASE/'scratch'
    xs,w=load(tmp/(data+'.npz'))
    with np.load(tmp/(name+'-state.npz')) as a:
        x=a['x']; k=int(a['k'])
        print('step',k,'N',x[0],'best',a['best'])
    m=moment(xs,x,11)
    out=tmp/(name+str(k)+'.npz')
    save(out,xs,x)
    show(out.name,m)
    for d in (7,9,11):
        print('d',d,'pivots',[[float(v) for v in pivots(G)] for G in matrices(m,d)])
    print(out.name,sha256(out.read_bytes()).hexdigest())
if __name__=='__main__':main()
