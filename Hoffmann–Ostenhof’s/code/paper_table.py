"""Write a compact, directly checkable table for one hit on each short circuit."""
from pathlib import Path
from check_weights import read,allwords,features,require

def key(n,i,m):
    return min(sum(1<<((s*(j-i))%n) for j in range(n) if m>>j&1) for s in (1,-1))

def main():
    basic=read(Path('certificates/basic.txt'))
    out=[r'\begin{tabular}{@{}r@{\qquad}l@{}}',r'\toprule',
         r'$n$ & Nonzero pairs $(q,W_n(q))$\\',r'\midrule']
    for n in range(2,14):
        T=basic[n,()]
        row={key(n,i,m):x for (i,m),x in T.items()}
        for w in allwords(n):
            s=0
            for (i,m),a in features(w):
                z=row.get(key(n,i,m),0)
                require(z==T.get((i,m),0),'compression')
                s+=a*z
            require(s>0,'positivity')
        print(n,len(row))
        pairs=sorted(row.items())
        if n>=3:out.append(r'\addlinespace[2pt]')
        for k in range(0,len(pairs),6):
            y=r'\quad '.join(f'({q},{v})' for q,v in pairs[k:k+6])
            out.append((str(n) if not k else '')+' & $'+y+r'$\\')
    out.extend([r'\bottomrule',r'\end{tabular}',''])
    Path('paper/compact.tex').write_bytes('\n'.join(out).encode('ascii'))
if __name__=='__main__':main()
