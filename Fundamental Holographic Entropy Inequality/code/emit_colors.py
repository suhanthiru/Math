"""Generate the purely propositional part of the three-midpoint proof."""
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import re

def refutation(lines):
    clauses=[tuple((w.split()[-1],not w.startswith('¬')) for w in q.split(' ∨ ')) for q in lines]
    def h(x):return 'v'+x
    def close(index,u=None):
        # The arguments in scope refute all literals except possibly u.
        # Assume its opposite too and eliminate the disjunction.
        C=clauses[index]
        def visit(k,term):
            x,b=C[k]
            arg='tmp' if x==u else h(x)
            other=term if k+1==len(C) else 'p'
            ans=(arg+' '+other) if b else (other+' '+arg)
            if k+1==len(C):return ans
            return f'Or.elim {term} (fun p => {ans}) (fun q => {visit(k+1,"q")})'
        return visit(0,'h'+str(index))
    def solve(bind,level):
        lead='  '*level
        known=bind.copy()
        acts=[]
        while True:
            remaining=[];choice=None
            for i,C in enumerate(clauses):
                if any(known.get(x)==b for x,b in C):continue
                free=[(x,b) for x,b in C if x not in known]
                if not free:
                    tail=[lead+'exact '+close(i)]
                    needed={x for x,b in C}
                    break
                if len(free)==1:choice=(i,*free[0])
                remaining.append(free)
            else:
                if choice:
                    i,x,b=choice
                    known[x]=b;acts.append((i,x,b))
                    continue
                assert remaining,'satisfiable'
                cnt=Counter()
                for free in remaining:
                    for x,b in free:cnt[x]+=2**(5-len(free))
                x=cnt.most_common(1)[0][0]
                known[x]=True
                A,X=solve(known,level+1)
                known[x]=False
                B,Y=solve(known,level+1)
                tail=[lead+f'by_cases {h(x)} : {x}']
                for child in (A,B):
                    child[0]=lead+'· '+child[0].lstrip()
                    tail.extend(child)
                needed=(X|Y)-{x}
            break
        for i,x,b in reversed(acts):
            if x not in needed:continue
            proof='fun tmp => '+close(i,x)
            if b:proof='Classical.byContradiction ('+proof+')'
            sign='' if b else '¬ '
            tail.insert(0,lead+f'have {h(x)} : {sign}{x} := '+proof)
            needed.update(y for y,_ in clauses[i])
            needed.remove(x)
        return tail,needed
    lines,used=solve({},1)
    assert not used
    return lines
def generate():
    colors=range(4);split=range(3);d=3
    out=['''/- Number the split stars 0,1,2. The remaining star has index 3.
   cSTX means color X occurs after UU at 2S+T.
   mSTUX means color X occurs after UU at 2S+T+U (T < U).
   tX marks a color after the universal slots at 0+1+2.
   fX means color X occurs at (1,1,1,2).
   This theorem only needs choices of one color per c and one common t.
   The hypotheses use ordinary propositions. There is no compiled checker. -/
namespace ColorLogic
set_option maxHeartbeats 4000000
theorem noThree''']
    names=[];hyp=[]
    def clause(h):
        if ' → ' in h:
            x,y=h.split(' → ')
            h='¬ '+x+' ∨ '+y
        if h.startswith('¬ ('):
            h=' ∨ '.join('¬ '+s for s in h[3:-1].split(' ∧ '))
        hyp.append(h)
    def c(s,t,x):return f'c{s}{t}{x}'
    def m(s,t,u,x):return f'm{s}{min(t,u)}{max(t,u)}{x}'
    for t in split:
        for s in colors:
            if s==t:continue
            a=[c(s,t,x) for x in colors if x not in (s,t)]
            names.extend(a)
            clause(' ∨ '.join(a))
    for s in colors:
        for t,u in combinations([j for j in split if j!=s],2):
            a=[m(s,t,u,x) for x in colors]
            names.extend(a)
            # At a four-unit word the two slots after UU are distinct,
            # by restriction from the full triple. No single color suffices.
            for trio in combinations(a,3):clause(' ∨ '.join(trio))
            for trio in combinations(a,3):clause('¬ ('+' ∧ '.join(trio)+')')
            for j in (t,u):
                for x in colors:
                    if x not in (j,s):clause(f'{c(s,j,x)} → {a[x]}')
    names.extend(f't{x}' for x in colors);names.extend(f'f{x}' for x in colors)
    clause('t0 ∨ t1 ∨ t2 ∨ t3')
    for i,j,k in permutations(split):
        # If i belongs to M_d(i,j), then c_ij may not equal d.
        clause(f'{m(d,i,j,i)} → ¬ {c(i,j,d)}')
        if j<k:
            for x in colors:clause(f't{x} → {m(i,j,k,x)}')
        if i<j:
            # The word 2i+2j+k already contains the two complementary colors.
            mi=lambda x:m(i,j,k,x)
            mj=lambda x:m(j,i,k,x)
            for x in [mi(i),mj(i)]:
                for y in [mi(j),mj(j)]:
                    clause(f'¬ ({x} ∧ {y})')
            for x in colors:clause(f'{m(d,i,j,x)} → f{x}')
    for x in colors:clause(f't{x} → f{x}')
    clause('¬ (f0 ∧ f1 ∧ f2 ∧ f3)')
    for i in range(0,len(names),6):out.append('    ('+' '.join(names[i:i+6])+' : Prop)')
    proof=refutation(hyp)
    used=set(re.findall(r'\bh[0-9]+\b','\n'.join(proof)))
    for j,x in enumerate(hyp):
        label=f'h{j}'
        if label not in used:label='_'+label
        out.append(f'    ({label} : {x})')
    out+=['    : False := by']+proof+['','#print axioms noThree','end ColorLogic']
    return '\n'.join(out)+'\n'
if __name__=='__main__':Path('lean/Colors.lean').write_text(generate(),encoding='utf-8')
