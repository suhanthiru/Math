"""Replay the exchange inequalities with integer arithmetic. No solver."""
from exchange_basis import table
from pathlib import Path

def pd(H):
    # Congruence by block elimination, multiplying by the positive pivot.
    while H:
        a=H[0][0]
        assert a>0
        H=[[a*H[i][j]-H[i][0]*H[0][j] for j in range(1,len(H))] for i in range(1,len(H))]

def main():
    (P,D,V),names,B=table()
    assert len(B)==81 and len(P)==50
    specs=[(1,0,9),(15,7,42),(81,40,160)]
    rows=Path(__file__).with_name('exchange.txt').read_text(encoding='ascii').splitlines()
    assert len(rows)==len(specs)
    for line,expected in zip(rows,specs):
        a,b,c,d,*y=map(int,line.split())
        assert (a,b,c)==expected and d>0 and len(y)==202
        r=[-d*(256*a*int(p)-16*b*int(q)-c*int(v)) for p,q,v in zip(P,D,V)]
        off=0
        for block in B:
            n=len(block)
            H=[[0]*n for i in range(n)]
            for i in range(n):
                for j in range(i+1):
                    H[i][j]=H[j][i]=y[off]
                    off+=1
            pd(H)
            for i in range(n):
                for j in range(n):
                    for l,x in enumerate(block[i,j]):
                        r[l]+=H[i][j]*int(x)
        assert off==len(y) and not any(r)
        print('target',a,b,c,'positive definite',len(B),'entries',off,'max integer residual',max(map(abs,r)),'denominator bits',d.bit_length())
    print('all exchange checks passed')

if __name__=='__main__':main()
