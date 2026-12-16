"""Regenerate the TeX tables from the certificates that Lean checks."""
from pathlib import Path
import json

data=json.loads(Path('proofs/local.json').read_text())
def save(name,lines):
    Path('paper',name+'.tex').write_bytes(('\n'.join(lines)+'\n').encode('ascii'))
def literal(word):
    return r'\texttt{'+word+'}'
def heading(cols,first):
    return [r'\centering\small',r'\begin{tabular}{@{}'+cols+'@{}}',
            r'\toprule',first+r'\\',r'\midrule']
def footer():
    return [r'\bottomrule',r'\end{tabular}']

rep=heading('rrlrl l',r'$n$&$m$&Word&Count&Case&Certificate without chords')
more=heading('lll',r'Word&Chords&Certificate')
tags={'ordinary':r'$\mathrm{O}$','reduce':r'$\mathrm{R}$','pack':r'$\mathrm{S}$','P':r'$P$'}
for row in data['pairs']:
    w=literal(row['word'])
    c=row['cert']
    if row['chords']:
        if row['action']=='T':
            continue
        chords=', '.join(f'({a},{b})' for a,b in row['chords'])
        more.append(w+'&$'+chords+'$&'+literal(c)+r'\\')
    else:
        col=literal(c) if isinstance(c,str) else 'identity'
        rep.append(f"{row['n']}&{row['m']}&{w}&{row['orbit']}&{tags[row['action']]}&{col}"+r'\\')
save('representatives',rep+footer())
save('extra',more+footer())
xs=heading(r'r l @{\hspace{2.4em}} r l',r'$i$ & Coloring & $i$ & Coloring')
for i in range(6):
    xs.append(f"{i} & {literal(data['expand'][i])} & {i+6} & {literal(data['expand'][i+6])}"+r'\\')
save('expansions',xs+footer())
