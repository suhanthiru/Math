"""Upper bounds at 488 and the three-spaces 468 and 474 containing such a line.
Uses only one independently checked example of length 23. The integer
index refers to the binary catalogue prepared by ../catalogue.py.
"""
from upper import *
from uppers import check,DATA,table_rows
from itertools import islice,combinations

def line488(x,y):
    return x!=y and sorted([rk[x],rk[y],rk[x^y]])==[2,2,3]
def candidates(s):
    for h,t in enumerate(zip(*s)):
        ct=Counter(t)
        for x,y in combinations(sorted(ct),2):
            if line488(x,y) and ct[x]+ct[y]+ct[x^y]==3:
                yield h,x,y
def main():
    file=Path('seed488.json')
    if file.exists():
        src=json.loads(file.read_text())
        terms=src['terms']
    else:
        k=25722
        terms=next(islice(reps(),k,k+1))
        src={'record':k,'terms':terms}
    assert len(verify(terms,[]))==23
    h,x,y=next(candidates(terms))
    print('base',src['record'],h,x,y,x^y)
    records={}
    for lab in (488,468,474):
        U=span(table_rows()[lab][2])
        g,j=transporter(x,y,U)
        f=[action(g,j,I,t)for t in rotate(terms,h)]
        assert len(verify(f,[]))==23
        v=verify(f,U)
        assert len(v)==20
        records[lab]=v
        print(lab,'transport',g,j,'kernel',U,'rank at most',len(v))
    check(records)
    if not file.exists():file.write_text(json.dumps(src,indent=1)+'\n',encoding='ascii')
    for lab,values in records.items():
        p=DATA/f'{lab}.json'
        if p.exists():assert json.loads(p.read_text())==list(map(list,values))
        else:p.write_text(json.dumps(values)+'\n',encoding='ascii')
if __name__=='__main__':main()

