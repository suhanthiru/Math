"""Independently enclose G and the quadratic scale for archived Gram factors."""
import argparse,json
from pathlib import Path
import mpmath as mp
from interval_gram import evaluate,require,acb,arb,ctx
from independent import mi,gram_from_decimal

def scale(f):
    W=[[acb(arb(x),arb(y)) for x,y in zip(row,col)]
       for row,col in zip(f["re"],f["im"])]
    w=acb(-1,arb(3).sqrt())/2
    norm=sum(abs(t)**2 for row in W for t in row)
    n=len(W[0])
    def stats(mode):
        tbl=[]
        for a in range(2):
            row=[]
            for b in range(3):
                if mode==0:
                    q=sum(abs(t)**2 for t in W[3*a+b])/norm
                else:
                    q=sum(abs(sum((-1)**(a*i)*w**((-b*j)%3)*W[3*i+j][k]
                        for i in range(2) for j in range(3)))**2 for k in range(n))/(6*norm)
                row.append(q)
            tbl.append(row)
        mass=[a+b for a,b in zip(*tbl)]
        require(sum(mass).contains(1) and all(u>0 for u in mass),'column masses')
        dif=[a-b for a,b in zip(*tbl)]
        v=sum(dif)
        return v,sum((s-v*p)**2/p for p,s in zip(mass,dif))
    z,q=stats(0)
    x,r=stats(1)
    return x*x*q+z*z*r

def enclose(f,independent=False):
    precs=(192,320,512,768,1024)
    prev=None
    completed=0
    for bits in precs:
        ctx.prec=bits
        try:
            raw=evaluate(f)
            N=scale(f)
            if not N>0:continue
        except (ValueError,ArithmeticError,ZeroDivisionError):
            continue
        if prev is not None:
            require(all(x.overlaps(y)for x,y in zip(prev,raw+(N,))),'precision mismatch')
        prev=raw+(N,)
        g=raw[-1]
        a=g/N
        if not (a>0 or a<0):continue
        completed+=1
        if completed>=2:break
    if completed<2:raise ArithmeticError('sign unresolved, retain factor and increase precision')
    if independent or g<0:
        mp.mp.dps=122
        h=mi(gram_from_decimal(f),dps=122)
        for p,q in zip(raw,h):
            require(abs(p-arb(mp.nstr(q,106)))<arb('1e-55'),'mpmath mismatch')
    return dict(bits=bits,quant=str(raw[0]),iq=str(raw[1]),ir=str(raw[2]),gap=str(g),
          N=str(N),ratio=str(a),negative=bool(g<0),below18=bool(18*g<N),
          above18=bool(18*g>N),verified_float=float(a),verified_gap=float(g))

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument("--dir",type=Path,default=Path("results/normalized"))
    pa.add_argument("--log",type=Path,default=Path("tmp/normalized-verified.jsonl"))
    pa.add_argument("--total",type=int)
    pa.add_argument("--all-mp",action="store_true")
    opt=pa.parse_args()
    paths=sorted(opt.dir.glob('*.json'))
    assert paths and (opt.total is None or [int(t.stem)for t in paths]==list(range(opt.total)))
    ids=set();rows=[];ver=set()
    for path in paths:
        row=json.loads(path.read_text(encoding="ascii"),parse_float=str)
        i=row["id"]
        assert i==int(path.stem) and i not in ids
        ver.add((row['version'],row['steps'],row['digest']))
        ids.add(i);rows.append(row)
    assert len(ver)==1
    best=min(rows,key=lambda r:float(r["ratio"]) if r["ratio"] is not None else float("inf"))
    opt.log.parent.mkdir(exist_ok=True,parents=True)
    checked=[]
    with opt.log.open('w',encoding='ascii') as fh:
        for r in rows:
            status=enclose(r['factor'],opt.all_mp or r['id']==best['id'] or float(r['gap'])<1.e-10)
            record=dict(id=r['id'],**status)
            print(json.dumps(record),file=fh,flush=True)
            checked.append(record)
            require(abs(float(r['gap'])-status['verified_gap'])<1.e-10,'record and factor')
            if status['negative']:print('NEGATIVE G on exact factor',r['id'],status,flush=True)
    print('specification',ver)
    print('rows, converged, raw negative, verified negative, certified ratio < 1/18',
          len(rows),sum(r['success'] for r in rows),sum(float(r['gap'])<0 for r in rows),
          sum(c['negative'] for c in checked),sum(c['below18'] for c in checked))
    print('certified ratio > 1/18',sum(c['above18'] for c in checked))
    for k in ['verified_float','verified_gap']:
        r=min(checked,key=lambda z:z[k])
        print('minimum',k,'id',r['id'],'ratio',r['ratio'],'G',r['gap'],'N',r['N'])
    for mask in range(6):
        v=[c for c in checked if c["id"]%6==mask]
        if v:
            r=min(v,key=lambda e:e['verified_float'])
            print(mask,len(v),r['id'],r['verified_float'],r['verified_gap'])
if __name__=="__main__": main()
