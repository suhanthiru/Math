"""Read the certificate strings back out of the LaTeX source.

This is deliberately separate from the table writer. The local checker
validates proofs/local.json. Here the printed strings, exceptional maps
and chord orders are compared with the checked data in that file.
"""
from pathlib import Path
import json
import re


def rows(name):
    text=Path(f'paper/{name}.tex').read_text()
    table=text.split(r'\midrule')[1].split(r'\bottomrule')[0].strip()
    for line in table.splitlines():
        assert line.endswith(r'\\')
        yield [s.strip() for s in line[:-2].split('&')]


def literal(x):
    return re.fullmatch(r'\\texttt\{([0-9a-]+)\}',x)[1]


def check():
    data=json.loads(Path('proofs/local.json').read_text())
    rep={}
    extra={}
    labs={'P':'$P$', 'ordinary':r'$\mathrm{O}$', 'reduce':r'$\mathrm{R}$', 'pack':r'$\mathrm{S}$'}
    for n,m,w,k,op,c in rows('representatives'):
        word=literal(w)
        assert word not in rep
        rep[word]=(int(n),int(m),int(k),op,c if op=='$P$' else literal(c))
    for w,cs,c in rows('extra'):
        assert cs[0]==cs[-1]=='$'
        parts=tuple((int(u),int(v)) for u,v in re.findall(r'\(([0-9]+),([0-9]+)\)',cs))
        assert cs[1:-1]==', '.join(f'({u},{v})' for u,v in parts)
        key=literal(w),parts
        assert parts and key not in extra
        extra[key]=literal(c)
    dense=Path('paper/dense.tex').read_text()
    t=0
    for r in data['pairs']:
        w=r['word']
        a=r['action']
        c=r['cert']
        if not r['chords']:
            if a=='P':
                assert c==list(range(10))
                c='identity'
            assert rep.pop(w)==(r['n'],r['m'],r['orbit'],labs[a],c)
        elif a=='T':
            assert w=='02513' and r['chords']==[[9,11]]
            assert r',\ '.join(map(str,c))+'.' in dense
            t+=1
        else:
            assert a=='pack'
            assert extra.pop((w,tuple(map(tuple,r['chords']))))==c
    assert not rep and not extra and t==1
    colors={}
    for i,a,j,b in rows('expansions'):
        assert int(i) not in colors and int(j) not in colors
        colors.update({int(i):literal(a),int(j):literal(b)})
    assert colors==dict(enumerate(data['expand']))
    print('All three printed certificate tables and the Tietze map match the checked records.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    check()
