"""Vertices incident only to white edges, over the supplied tables through 22."""
from pathlib import Path
from hashlib import sha256
from flows import analyze,graph6
from replay import sources
import gzip,json

def require(ok,*where):
    if not ok:raise ValueError(where)

def main():
    lab=[]
    for file,count,digest in sources():
        if not file.name.startswith('cub') or int(file.name[3:5])>22:continue
        n=int(file.name[3:5]);m=n*3//2;limit=6 if n==6 else 4
        h=sha256();r=0;examined=0;ext=[]
        with gzip.open(file) as z:
            for line in z:
                g,_,_,_,w,_=line.split(b'\t',5)
                h.update(g+b'\n');r+=1
                if w==b'-':continue
                black=((1<<m)-1)^int(w,16)
                if n-2*black.bit_count()>limit:continue
                examined+=1
                x,E=graph6(g);require(x==n)
                R=[j for j in range(m) if black>>j&1]
                free=sorted(set(range(n))-{u for j in R for u in E[j]})
                if len(free)>limit:continue
                require(len(free)==limit, g,free)
                S=analyze(n,E)
                require(S[None] is not None and [j for j in range(m) if S[j] is None]==R,g)
                ext.append(dict(row=r,graph6=g.decode(),vertices=free,black=R))
        require(count==r and h.hexdigest()==digest and ext,n)
        print(n,r,examined,limit,len(ext),flush=True)
        lab.append(dict(n=n,rows=r,examined=examined,minimum=limit,examples=ext))
    require([len(x['examples']) for x in lab]==[1,2,1,1,2,2,4,5,9,12])
    Path('certificates/white_stars.json').write_text(json.dumps(lab,indent=1)+'\n',encoding='ascii')

if __name__=='__main__':main()
