"""A finite outer problem for exactly two nonintegral terms of any depth.
No arguments: run exact positive/negative tests, including a mod-4 separator.
--cnf FILE: generate the necessary binary problem for matrix multiplication.
--model FILE: verify a DIMACS assignment (v lines), then test the exact
              linear mod-4 criterion for the given pole depth.
Run with assertions enabled. Does not claim to solve the full CNF.
"""
import argparse
from itertools import product
from pathlib import Path
import json

# Vectors 0..5 = a,b,c,x,y,z. Others are triples of regular factors.
L = [(3,1,2),(0,4,2),(0,1,5)]
Q = [(3,4,2),(3,1,5),(0,4,5)]
H = (3,4,5)
def base(m):
    return L+[(i,i+1,i+2) for i in range(6,6+3*m,3)]

def tensor(rows,depth):
    n=len(rows[0])
    t=2**depth
    blocks=base((len(rows)-6)//3)
    triples=[(1,b) for b in blocks]+[(t,b) for b in Q]+[(t*t,H)]
    return [sum(d*rows[u][i]*rows[v][j]*rows[w][k] for d,(u,v,w) in triples)
            for i,j,k in product(range(n),repeat=3)]

def lift(rows,target,depth):
    """All first lifts of a fixed residue are governed by one GF(2) system.
    Output a solution modulo 4, or the equation indices whose XOR proves 0=1.
    """
    n=len(rows[0])
    assert depth>=1 and len(rows)>=6 and len(rows)%3==0
    assert len(target)==n**3 and all(len(r)==n and set(r)<={0,1} for r in rows)
    assert all(any(r) for r in rows)
    assert all(rows[i]!=rows[i+3] for i in range(3))
    blocks=base((len(rows)-6)//3)
    value=tensor(rows,depth)
    if any((a-b)%2 for a,b in zip(value,target)):
        raise ValueError('residue fails a binary coefficient')
    eq=[]
    for h,pos in enumerate(product(range(n),repeat=3)):
        lhs=0
        for tri in blocks:
            for mode in range(3):
                if all(rows[tri[q]][pos[q]] for q in range(3) if q!=mode):
                    lhs ^= 1<<(n*tri[mode]+pos[mode])
        eq.append((lhs,((target[h]-value[h])//2)%2))
    piv={}
    for i,(v,b) in enumerate(eq):
        cert=1<<i
        while v:
            j=v.bit_length()-1
            if j not in piv:
                piv[j]=(v,b,cert)
                break
            w,c,d=piv[j]
            v,b,cert=v^w,b^c,cert^d
        if not v and b:
            sub=[h for h in range(n**3) if (cert>>h)&1]
            x=y=0
            for h in sub: x^=eq[h][0]; y^=eq[h][1]
            assert (x,y)==(0,1)
            return {'inconsistent_rows':sub}
    ans=0
    for j,(v,b,_) in sorted(piv.items()):
        if (ans&v).bit_count()%2 != b:
            ans|=1<<j
    new=[[z+2*((ans>>(n*j+i))&1) for i,z in enumerate(r)] for j,r in enumerate(rows)]
    assert all((a-b)%4==0 for a,b in zip(tensor(new,depth),target))
    return {'mod4':new,'jacobian_rank':len(piv)}

def target_mm():
    return [int(i%3==j//3 and k==3*(i//3)+j%3) for i,j,k in product(range(9),repeat=3)]

def cnf(path):
    # Variable 1+9*r+j is entry j of vector r. Remaining variables are gates.
    num=66*9
    clauses=[]
    def fresh():
        nonlocal num
        num+=1
        return num
    def xor(x,y):
        z=fresh()
        clauses.extend([(x,y,-z),(x,-y,z),(-x,y,z),(-x,-y,-z)])
        return z
    def conjunction(*xs):
        z=fresh()
        clauses.extend([(-z,x) for x in xs])
        clauses.append((z,*[-x for x in xs]))
        return z
    r=[[1+9*h+i for i in range(9)] for h in range(66)]
    clauses.extend(r)
    for i in range(3):
        clauses.append([xor(x,y) for x,y in zip(r[i],r[3+i])])
    # Share each first-two-factor AND across all output coordinates.
    pairs={(u,v,i,j):conjunction(r[u][i],r[v][j]) for u,v,_ in base(20)
           for i,j in product(range(9),repeat=2)}
    for (i,j,k),b in zip(product(range(9),repeat=3),target_mm()):
        atoms=[conjunction(pairs[u,v,i,j],r[w][k]) for u,v,w in base(20)]
        z=atoms[0]
        for y in atoms[1:]:
            z=xor(z,y)
        clauses.append((z if b else -z,))
    with Path(path).open('w',encoding='ascii',newline='\n') as f:
        print('p cnf',num,len(clauses),file=f)
        for c in clauses: print(*c,0,file=f)
    print(num,'variables,',len(clauses),'clauses')

def check_model(path,depth):
    values={}
    for l in Path(path).read_text().splitlines():
        if l.startswith('v '):
            for x in map(int,l[2:].split()):
                if not x: continue
                assert values.setdefault(abs(x),int(x>0))==int(x>0)
    rows=[[values[1+9*h+i] for i in range(9)] for h in range(66)]
    return lift(rows,target_mm(),depth)

def controls():
    # W on a 2 x 2 x 2 block, padded to 9. In the standard residue the
    # three double-change rows form a dual obstruction at depth one.
    e,f=[1]+[0]*8,[0,1]+[0]*7
    rows=[e,e,e,f,f,f]
    W=[int(i+j+k==1) for i,j,k in product(range(9),repeat=3)]
    out=lift(rows,W,1)
    assert out=={'inconsistent_rows':[10,82,90]}
    assert 'mod4' in lift(rows,W,2)
    test=[r.copy() for r in rows]
    test[4][2]=2
    changed=tensor(test,1)
    assert 'mod4' in lift(rows,changed,1)
    # Verify the divided difference on mixed input and a regular term.
    u=test+[f,e,f]
    for t in (2,4,8):
        data=tensor(u,t.bit_length()-1)
        for v,(i,j,k) in zip(data,product(range(9),repeat=3)):
            a,b,c,x,y,z=[r[q] for r,q in zip(u,(i,j,k,i,j,k))]
            assert t*(v-f[i]*e[j]*f[k])==(a+t*x)*(b+t*y)*(c+t*z)-a*b*c
    print('Divided differences and mod-4 tests passed. Dual for W:',out)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cnf')
    p.add_argument('--model')
    p.add_argument('--depth',type=int,default=1)
    a=p.parse_args()
    controls()
    if a.cnf: cnf(a.cnf)
    if a.model: print(json.dumps(check_model(a.model,a.depth)))

