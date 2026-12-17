"""Audit the finite search accounts. Generate the numerical TeX files.
Default is strict. --draft uses the fully cross-checked preceding order.
"""
import argparse
import json, gzip, hashlib, re
from itertools import zip_longest
from collections import Counter
from run import SIZES, ROOT, OUT, DATA, catalog, survivor, check, chunks
from audit import check_chunks

MAN=ROOT/'manuscript'
def read(name):
    return json.loads((OUT/(name+'.json')).read_text())

def fmt(n):
    return f'{n:,}'.replace(',',r'\,')

def table(lines):
    return '\n'.join(' & '.join(map(fmt,line))+r'\\' for line in lines)

def send(name,text,write):
    f=MAN/(name+'.tex')
    if write:
        f.write_text(text.strip()+'\n',encoding='utf-8')
    else:
        check(f.read_text(encoding='utf-8')==text.strip()+'\n','stale TeX '+name)

def check_core(n,draft,full):
    screen=read(f'screen{n}')
    paths=read(f'paths{n}')
    claimed={p:h for h,p in map(str.split,(DATA/'sha256.txt').read_text().splitlines())}
    check(screen['n']==n and screen['rows']==SIZES[n])
    check(screen['marks']==SIZES[n]*3*n//2)
    check(screen['input_sha256']==claimed[catalog(n).name])
    if full or n<=28:
        with catalog(n).open('rb') as f:
            check(hashlib.file_digest(f,'sha256').hexdigest()==screen['input_sha256'])
    with survivor(n).open('rb') as f:
        check(hashlib.file_digest(f,'sha256').hexdigest()==screen['output_sha256'])
    incomplete=draft and n==38 and not (OUT/'solve38.json').is_file()
    tested=nodes=0
    with (OUT/f'rot{n}.log').open('rb') as log, survivor(n).open('rb') as masks:
        for raw,b in zip_longest(chunks(masks,16384),log):
            check(raw)
            count=0
            for line in raw.splitlines():
                code,word=line.split()
                check(code[0]==63+n and len(code)==1+(n*(n-1)//2+5)//6)
                mask=int(word,16)
                check(0<mask<1<<(3*n//2))
                count+=mask.bit_count()
            if not (incomplete and b is None):
                check(b and b.startswith(f'# ({n}, 1, 0, 1) Totals '.encode()))
                a=list(map(int,re.findall(rb': (\d+)',b)))
                check(len(a)==6 and a[:-1]==[count,count,0,0,0])
                nodes+=a[-1]
            tested+=count
    if not incomplete:
        check(read(f'solve{n}')==dict(n=n,solved=tested,positive=0,nodes=nodes))
    check(tested==screen['kept']==paths['tested'] and not paths['hits'])
    check(0<=paths['inconsistent']<=tested and 0<=paths['weight']<=(tested<<(n-2)))
    return [SIZES[n],screen['marks'],tested]

def check_arms(n,draft):
    a=read(f'arms{n}')
    m=n*3//2
    check(a['graphs']==SIZES[n] and a['pairs']==a['graphs']*(m*(m-1)//2-3*n))
    check(a['positive']==a['maps']==len((OUT/f'arms{n}.txt').read_bytes().splitlines()))
    v=read('armverify')[str(n)]
    check(a['maps']==sum(v['contacts']) and (n==28 or not v['centers']))
    if n in (22,24,26):
        log=OUT/f'outer{n}.log'
        if draft and not log.exists():return
        t=[list(map(int,re.findall(r': (\d+)',line))) for line in log.read_text().splitlines() if line.startswith('#')]
        check(len(t)==3 and all(row[:2]==[a['pairs']]*2 for row in t))
        check(t[0][2:5]==[a['positive'],v['contacts'][0],a['maps']])
        check(all(row[2:5]==[0]*3 for row in t[1:]))

def sphere(N,write):
    c=read(f'compare{N}'); l=read(f'lift{N}')
    a,b=Counter(),Counter()
    for n,t in l['orders'].items():
        n=int(n)
        check(0<n<=4*N and n%2==0)
        (a if n%4 else b)[(n+2)//4]+=t
    check(c['root_reversal'] and c['reflection'])
    check(sum(a.values())==c['f2'] and sum(b.values())==c['f3'])
    check(c['spheres']==l['count']==c['f2']+c['f3'])
    check(len(l['fallback'])==6)
    with gzip.open(OUT/f'matching{N}.gz','rb') as f:
        direct={}
        i=0
        for i,line in enumerate(f,1):
            if line.startswith(b'!'): direct[i]=line.decode().strip()
        check(i==c['spheres'] and direct=={r['id']:r['matching'] for r in l['fallback']})
    for prefix in ('sphere','fans'):
        rows=(OUT/f'{prefix}{N}.log').read_text().splitlines()
        for k in range(4,N+1):
            v,j,x,y=map(int,rows[k-4].split())
            check(v==k and a[k]==x and b[k]==y)
    blocks=[]
    start=4
    for stop in list(range(10,N,10))+[N]:
        x,y=(sum(d[i] for i in range(start,stop+1)) for d in (a,b))
        blocks.append((f'{start}--{stop}',x,y,x+y))
        start=stop+1
    report='\n'.join(f'{s} & {fmt(i)} & {fmt(j)} & {fmt(t)}'+r'\\' for s,i,j,t in blocks)
    tex=r"""
\begin{theorem}\label{thm:girth}
There is no admissible $(Y,m)$ with girth at least six and
$|V(Y)|\le \Girthbound$.
\end{theorem}
\begin{proof}
Apply Proposition~\ref{prop:decoration} and the two enumerations
above with $v\le """+str(N)+r"""$. The entries count rooted oriented
decorations. We keep the direction of $AB$ and the surface
orientation. A symmetry can identify some choices of this data.
\begin{center}
\begin{tabular}{rrrr}
\toprule
$v$ & $f=2$ & $f=3$ & colorable lifts\\
\midrule
"""+report+r"""
\midrule
Total & """+' & '.join(fmt(c[key]) for key in ('f2','f3','spheres'))+r"""\\
\bottomrule
\end{tabular}
\end{center}
The two sets agree exactly. There is a verified coloring for each
lift, using a direct matching in six cases of orders $24$ and $28$.
The experiment includes the entire class specified by the equation
and the stated marking restrictions, so extra cases with short cycles
cause no problem. The lists, certificates and tests are described in
Appendix~\ref{sec:reproduce}.
\end{proof}"""
    send('spherecounts',tex,write)
    return c

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--draft',action='store_true')
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--hash-catalogues',action='store_true')
    ap.add_argument('--sphere',type=int,default=64)
    ap.add_argument('--date',default='16 December 2026')
    args=ap.parse_args()
    N=args.sphere
    bound=38 if args.draft else 40
    rows=[];cat=[]
    for n in SIZES:
        cat.append(check_core(n,args.draft,args.hash_catalogues))
        if n<=28:
            check_arms(n,args.draft)
        if n+2>=bound:
            continue
        check_chunks(n)
        a,b=read(f'squares{n+2}'),read(f'audit{n+2}')
        check(a['doublings']==3*n*SIZES[n])
        check(not (OUT/f'squares{n+2}.hits').read_bytes())
        rows.append([n+2,SIZES[n],a['doublings'],a['tested_marks'],b['marks']])
    check([sum(ls) for ls in zip(*cat)]==[1484051649,83206744365,1838131])
    check([sum(ls) for ls in zip(*cat[:-3])]==[1918813,91594179,14570])
    check([sum(ls) for ls in zip(*cat[:7])]==[14009,583149,213])
    sums=[sum(ls) for ls in list(zip(*rows))[1:]]
    print('parents, children counted with multiplicity, marks A, marks B',sums)
    t=r"""
\begin{center}\small
\begin{tabular}{rrrrr}
\toprule
Child order & parents & insertions & marks I & marks II\\
\midrule
"""+table(rows)+r"""
\midrule
Total & """+' & '.join(map(fmt,sums))+r"""\\
\bottomrule
\end{tabular}
\end{center}
Here I and II count the marks reaching rotation search in the two
programs, with multiplicities. All hit counts were zero. Each parent
used in rejecting weak maps in the reduction is covered by the direct
search. Combining the two calculations excludes every reduced
admissible pair of order below $"""+str(bound)+r"""$."""
    if not args.draft:
        import cyclic5
        if args.hash_catalogues:cyclic5.digest()
        cyclic5.validate(not args.hash_catalogues)
        a,b=read('squares40'),read('audit40')
        t+=r"""

\subsection{One more order with a square}\label{sec:order40}
For a \emph{smallest} counterexample, Proposition~\ref{prop:parentfive}
allows the order-$38$ parents to be restricted to the cyclically
five-edge-connected list of \cite{HoG}. Its size agrees with
Table~1 of \cite{BVO}. We used both programs again, now with
\file{src/cyclic5.py}. Input blocks consist of $4096$ records
except at the end.
\begin{center}\small
\begin{tabular}{rrrrr}
\toprule
Child order & parents & insertions & marks I & marks II\\
\midrule
"""+table([[40,cyclic5.NROWS,a['doublings'],a['tested_marks'],b['marks']]])+r"""
\bottomrule
\end{tabular}
\end{center}
Again both hit counts were zero. Consequently if a smallest closure
has a square its order is at least $42$. In particular, any admissible
closure of order $40$ would have girth exactly five and be cyclically
five-edge-connected. Indeed a nontrivial triangle reduction would give
a smaller closure, and without a square Theorem~\ref{thm:four}
excludes cyclic four-cuts. The computation does not search all
girth-five graphs of order $40$."""
    send('squarecounts',t,args.write)
    s=sphere(N,args.write)
    print('decorated spheres',s)
    keys=['ResearchDate','Ybound','Xbound','Girthbound','Finalbound','Primalbound']
    if not args.draft:
        # The two catalogue implementations certify order < 40.
        # The extra step uses ONLY completed reverse-search records.
        from trireport import emit
        emit(20,18,13,write=args.write)
        bound=42
    vals=[args.date,bound,bound-2,4*N,bound+18,(bound+14)//2]
    send('bounds','\n'.join(r'\newcommand{\%s}{%s}'%(k,v) for k,v in zip(keys,vals)),args.write)
    print('All accounting checks passed.' if not args.draft else 'Draft, preceding bounds only.')

if __name__=='__main__':main()
