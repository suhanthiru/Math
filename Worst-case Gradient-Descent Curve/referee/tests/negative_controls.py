"""Negative controls for the independent arithmetic checks. No original file changes."""
from argparse import ArgumentParser
import copy
from fractions import Fraction
import gzip
import json
from pathlib import Path
import traceback
from independent_grid import Q,Matrix,psd,matrices,rowcheck,rat
from independent_algebraic import verify

if not __debug__:
    raise RuntimeError("Assertions are required")


class InMemory:
    """Minimal read-only API for verify()."""
    def __init__(self,path,data):
        self.stem=path.stem
        self.name=path.name
        self.buf=json.dumps(data).encode("utf-8")

    def read_bytes(self):
        return self.buf


def main():
    ap=ArgumentParser()
    ap.add_argument("base",type=Path)
    ap.add_argument("--out",type=Path)
    a=ap.parse_args()
    results=a.base/"results"
    records=[]
    def reject(label,fn,func,phrase):
        try:
            fn()
        except AssertionError as err:
            last=traceback.extract_tb(err.__traceback__)[-1]
            assert last.name==func and phrase in last.line,(label,last.name,last.line)
            records.append(dict(control=label,where=func,check=phrase))
            print("Rejected",label,"at",func,flush=True)
            return
        raise AssertionError(label+" was accepted")

    with gzip.open(results/"grid.jsonl.gz","rt") as src:
        first=json.loads(next(src))
    rowcheck(first)
    assert (first["n"],first["h"],first["kappa"])==(1,"6/5","0")
    r=copy.deepcopy(first)
    r["weights"][0][2]="-11/5"
    reject("negative edge",lambda:rowcheck(r),"matrices","W[i,j] > 0")
    r=copy.deepcopy(first)
    r["weights"][0][2]="12/5"
    reject("positive but unbalanced flow",lambda:rowcheck(r),"matrices","value terms")
    r=copy.deepcopy(first)
    r["d"]=str(Fraction(r["d"])+Fraction(1,2**160))
    reject("false reciprocal by 2^-160",lambda:rowcheck(r),"rowcheck","d*opt")
    # Preserve all weights' signs, cancellation, the true reciprocal and
    # the zero slack at the attaining data. This destroys matrix positivity.
    r=copy.deepcopy(first)
    for w in r["weights"]:
        w[2]=str(Fraction(w[2])*(1+Fraction(1,2**160)))
    M=matrices(1,rat(r["h"]),rat(r["kappa"]),rat(r["d"]),r["weights"])
    v=Matrix([[1],[Q(5,11)],[Q(5,11)]])
    assert (v.transpose()*M*v)[0,0]==0 and M*v!=Matrix(3,1)
    reject("balanced rescaling by 1+2^-160",lambda:psd(M),"psd","negative characteristic")
    M=Matrix([[1,1],[1,1-Q(1,2**240)]])
    assert M[0,0]>0 and M[1,1]>0 and M.det()==-Q(1,2**240)
    reject("positive diagonal with determinant -2^-240",lambda:psd(M),"psd","negative characteristic")

    files=sorted((results/"certificates").glob("*.json"))
    path=next(p for p in files if json.loads(p.read_bytes())["root"])
    cert=json.loads(path.read_bytes())
    assert (cert["n"],cert["h"],cert["kappa"])==(3,"1","1/3")
    assert verify(path)["degree"]>1
    def test(title,fname,phrase):
        reject(title,lambda:verify(InMemory(path,r)),fname,phrase)
    r=copy.deepcopy(cert)
    r["root"].update(low="2",high="3")
    test("wrong real-root interval","reset","poly(cls.left)")
    r=copy.deepcopy(cert)
    r["squares"][0][0]="-1"
    test("negative square weight","verify","a>=0")
    r=copy.deepcopy(cert)
    r["examples"]["huber"]["triples"][-1][-1]="0"
    test("false terminal derivative","verify","points ==")
    r=copy.deepcopy(cert)
    # This added positive square is zero on the active Huber run, but
    # makes the coefficient equality false. Only polarization should fail.
    r["squares"].append([str(Fraction(1,2**160)),["-27/65","1","0","0","0"]])
    test("spurious square vanishing on the extremizer","verify","assert rhs ==")
    assert len(records)==9
    if a.out:
        a.out.write_text(json.dumps(records,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print("Both originals passed. All nine negative controls failed as intended.")


if __name__=="__main__":
    main()
