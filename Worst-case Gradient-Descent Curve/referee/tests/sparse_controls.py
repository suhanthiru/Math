"""Adversarial inputs to the two independent three-step verifiers.

The third mutation vanishes on h=3/2 but preserves all balance equations.
The final two solve the full kernel and balance conditions with a different
free weight. All multipliers stay positive, but the determinant is negative.
"""
import argparse
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import generate_sparse
import sparse
import sparse_grid


def mutate(record,pairs):
    tmp=deepcopy(record)
    for i,j,row in tmp["weights"]:
        if (i,j) in pairs:
            # p^9 (2r-1). Invisible at the center step, even for a sweep in k.
            row["9,1"]=row.get("9,1",0)+2
            row["9,0"]=row.get("9,0",0)-1
    return tmp


def det_at_endpoint(record):
    # A rational proof of indefiniteness in the actual rectangle. Read
    # twice the 3-by-3 matrix of the second checker, with no interpolation.
    table={(-1,-1):sparse_grid.unpack(record["denominator"])}
    table.update({(i,j):sparse_grid.unpack(d) for i,j,d in record["weights"]})
    data=sparse_grid.node(record["long_from_zero"],table,F(21,26),F(1,2))
    assert min(data[:-6])>0
    a,b,c,d,e,f=data[-6:]
    det=a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b
    assert min(a,d,f,a*f-c*c,d*f-e*e)>0 and det<0
    assert (a*d>b*b if record["long_from_zero"]==3 else a*d<b*b)
    return str(det)


def reject(table,expect,label,results):
    if expect.startswith("minor_"):
        results[label]={"det_at_21_26_and_half":det_at_endpoint(table)}
    else:
        results[label]={}
    for name,fun in [("centered",lambda t:sparse.check(t,check_normalization=False)),
                     ("grid",sparse_grid.run)]:
        try:
            fun(table)
        except AssertionError as problem:
            assert str(problem)==expect, (label,name,str(problem))
            results[label][name]=str(problem)
        else:
            raise RuntimeError(f"{name} accepted {label}")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--weights",type=Path,default=here.parent/"results"/"sparse_weights.json")
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    first,second=json.loads(args.weights.read_bytes())
    for t in (first,second):
        sparse.check(t,check_normalization=False)
        sparse_grid.run(t)
    out={}
    t=deepcopy(first)
    for e in t["weights"]:
        if e[:2]==[3,1]:
            e[:2]=[1,3]
    reject(t,"support","arrow",out)
    reject(mutate(first,{(2,1)}),"balance","directed",out)
    reject(mutate(second,{(1,2),(2,1)}),"kernel","symmetric",out)
    for option,pair in [(2,(F(1,3),F(4))),(3,(F(1,6),F(1)))]:
        t=generate_sparse.create(option,pair)
        reject(t,"minor_"+str(option),"indefinite_"+str(option),out)
    print(out)
    if args.out:
        args.out.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
