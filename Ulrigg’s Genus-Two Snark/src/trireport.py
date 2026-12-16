"""Cross-check the search tables and generate the two reverse-search tables."""
import argparse, json
from pathlib import Path
from run import OUT,check,ROOT
from metrics import send,fmt,table
import triang,octagons,tricheck

def compare(n):
    a=triang.verify('triang',n)
    b=triang.verify('independent',n)
    for k in ['min5','sig','hist']:
        check(a[k]==b[k],f'searches disagree on {k}')
    for k in ['trials','pairs','wheels','covered','hits']:
        check(a['stats'][k]==b['stats'][k])
    return a,b

def emit(top,disk,dual,write=False,draft=False):
    if not draft:
        check(top in (20,21) and dual>=20 and dual<=top and disk>=top-4)
        p=json.loads((OUT/'trisets13.json').read_bytes())
        check(p['maps']['count']==9854 and p['tests']==tricheck.local())
    stats=[]
    for v in range(20,top+1):
        if v<=dual:
            a,b=compare(v)
        else:
            a=triang.verify('triang',v)
            b=None
        if stats:
            z=stats[-1][1]
            check(a['min5'][:-1]==z['min5'] and a['sig'][1]==z['sig'][0])
        stats.append((v,a,b))
    if not stats:
        a,b=compare(13)
        stats=[(13,a,b)]
    counts=list(enumerate(stats[-1][1]['min5'],7))
    rows=[]
    for j in range(0,len(counts),3):
        r=[]
        for size,c in counts[j:j+3]:r.extend((str(size),fmt(c)))
        while len(r)<6:r.append('')
        rows.append(' & '.join(r)+r'\\')
    body='\n'.join(rows)
    tex=r"""
\begin{center}
\begin{tabular}{rr@{\qquad}rr@{\qquad}rr}
\toprule
$v$ & maps & $v$ & maps & $v$ & maps\\
\midrule
"""+body+r"""
\bottomrule
\end{tabular}
\end{center}
Here $v=|V(T)|$. For the openings, one pass with limit $v$ handles
A and C on $v$ vertices and B on $v-1$. The counts below include
all choices on each representative, with multiplicity.
\begin{center}\small
\begin{tabular}{rrrr}
\toprule
$n$ & A & B & C\\
\midrule
"""+table([[2*v,*[a['stats'][k] for k in ['trials','wheels','pairs']]] for v,a,b in stats])+r"""
\bottomrule
\end{tabular}
\end{center}
All these trials have checked colorings."""
    if top>dual:
        tex+=r"""
The comparison with II is through $v="""+str(dual)+r"""$.
The final row is by I alone. Its penultimate count and both
checksums at that order agree with the preceding runs."""
    send('tricounts',tex,write)

    if not draft:octagons.compare(disk,True)
    allrows=[]
    for h in range(1,disk+1):
        r=octagons.read(octagons.path(h))
        octagons.validate(r,h)
        allrows.append([r[k] for k in ('disks','processed','k4','k5a','k5b')])
    upto=13 if disk>=14 else disk-1
    f=lambda xs:[sum(t) for t in zip(*xs)]
    txt='1--'+str(upto)+' & '+table([f(allrows[:upto])])+'\n'
    txt+=table([[i+1,*row] for i,row in enumerate(allrows) if i>=upto])
    tex=r"""
\begin{center}\small
\setlength{\tabcolsep}{4pt}
\begin{tabular}{rrrrrr}
\toprule
$h$ & disks & retained & direct & A with wheel & B with wheel\\
\midrule
"""+txt+r"""
\midrule
Total & """+table([f(allrows)])+r"""
\bottomrule
\end{tabular}
\end{center}

The first count precedes symmetry and adjacency tests. The second
counts the retained disks. The last three columns count tests,
all of which have verified colorings. The largest central orders
covered by these three columns are $"""+str(2*disk+8)+r"""$,
$"""+str(2*disk+10)+r"""$ and $"""+str(2*disk+12)+r"""$, respectively."""
    if not draft:
        tex+=r"""
Consequently a smallest counterexample with a square needs at least
$"""+str(2*disk+12)+r"""$ central vertices. Without a square,
Sections~\ref{sec:opening} and \ref{sec:triang} exclude orders
$40$"""+(r" and $42$" if top==21 else "")+r""". The separate
catalogue computations cover every smaller order."""
    send('octcounts',tex,write)
    return stats
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--top',type=int,default=20)
    p.add_argument('--dual',type=int,default=20)
    p.add_argument('--disk',type=int,default=17)
    p.add_argument('--draft',action='store_true')
    p.add_argument('--write',action='store_true')
    emit(**vars(p.parse_args()))
