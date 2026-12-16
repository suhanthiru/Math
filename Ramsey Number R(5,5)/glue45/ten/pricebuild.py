"""Select the high-side dual inequalities. Sources are output of target.py."""
from pathlib import Path
def blocks(name):
    d={}
    with open(name+'.cert') as f:
        for line in f:
            assert line.startswith('P ')
            i,a,b,c=map(int,line.split()[1:])
            g=f.readline();w=f.readline()
            assert g.startswith('G ') and w.startswith('W ')
            d[i,a,b,c]=g+w+''.join(next(f) for _ in range(int(w.split()[1])))
    return d
if __name__=='__main__':
    with open('rate23.cert','w',newline='\n') as out:
        for e,m,prices in ((121,63,[(1,0,0,-7),(1,1,0,-4),(2,1,0,-2)]),
                           (122,2,[(1,0,0,-11),(1,1,0,-11),(1,2,0,-11),(2,1,0,-14)])):
            raw=blocks('beta'+str(2*(e-115)))
            for i in range(m):
                for a,b,c,k in prices:
                    print('P',e,i,a,b,c,k,file=out)
                    out.write(raw[i,a,b,c])
