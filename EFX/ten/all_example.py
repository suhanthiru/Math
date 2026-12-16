"""A second check of the ten-good example. No pruning or symmetry reduction.

Enumerate every ownership word. Evaluate the original deletion inequalities
on lists of goods, and also count the effect of skipping zero-value goods.
The output includes the example from page 22 of the note.
"""
import json
from itertools import product
from pathlib import Path
from collections import Counter
from hashlib import sha256

def test(rows,allocation):
    strong=weak=True
    for i,row in enumerate(rows):
        own=sum(row[g] for g in allocation[i])
        for bundle in allocation:
            total=sum(row[g] for g in bundle)
            for g in bundle:
                if total-row[g]>own:
                    strong=False
                    if row[g]>0:
                        return False,False
    return strong,weak

def main():
    rows=json.loads(Path(__file__).with_name('example.json').read_text())
    if len(rows)!=4 or any(len(row)!=10 or any(type(g)!=int or g<0 for g in row) for row in rows):
        raise ValueError('Wrong example data')
    if test([[1,2,0],[0,0,0],[0,0,0],[0,0,0]],[[0],[1,2],[],[]])!=(False,True):
        raise ValueError('Zero deletion control')
    expected=[[8,9],[0,6],[1,2,3,4,5],[7]]
    n=good=weak=hits=0
    digest=sha256()
    counts=Counter()
    for owner in product(range(4),repeat=10):
        y=[[],[],[],[]]
        for g,j in enumerate(owner):y[j].append(g)
        ok,loose=test(rows,y)
        n+=1
        weak+=loose
        if ok:
            good+=1
            hits+=int(y==expected)
            digest.update(bytes(owner))
            counts[tuple(sorted(map(len,y)))]+=1
    if (n,hits,good,weak)!=(1048576,1,1200,13369):raise ValueError('Bad enumeration')
    print('All complete words',n,'EFX0',good,'positive-only EFX',weak)
    print('Strong solutions by sorted bundle sizes',dict(sorted(counts.items())))
    print('SHA256 of strong ownership words',digest.hexdigest())
if __name__=='__main__':main()
