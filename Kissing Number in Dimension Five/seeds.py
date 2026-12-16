"""Generate Section 2 of Cohn and Rajagopal, arXiv:2412.00937v3."""
from itertools import combinations, product
from pathlib import Path
import json

def seeds():
    # All rows have squared norm 200. Divide by sqrt(200) for unit vectors.
    d = []
    for i,j in combinations(range(5),2):
        for a,b in product((-10,10), repeat=2):
            x = [0]*5
            x[i], x[j] = a,b
            d.append(x)
    l = [x for x in d if x[4] != 10] + [
        [*s,10] for s in product((-5,5), repeat=4) if s.count(-5)%2]
    def switch(c):
        return [x for x in c if sum(x) <= 0] + [
            [t+8 for t in x] for x in c if sum(x) == -20]
    return dict(D5=d,L5=l,Q5=switch(d),R5=switch(l))

if __name__ == "__main__":
    path = Path(__file__).parent / "controls"
    path.mkdir(exist_ok=True)
    for name, rows in seeds().items():
        if len(rows) != 40 or any(sum(t*t for t in x)!=200 for x in rows):
            raise ValueError(name)
        for x,y in combinations(rows,2):
            if sum(a*b for a,b in zip(x,y))>100:
                raise ValueError((name,x,y))
        (path/(name+".json")).write_text(json.dumps(dict(norm2=200,rows=rows))+"\n")
        print(name, "40 unit vectors, 780 inequalities verified")
