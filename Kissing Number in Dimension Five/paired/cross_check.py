"""Optional second check of --snap with Nyam-Osor's published checker 2.

This explicitly executes the pinned published Python source after checking
its SHA-256. It never writes that source to disk. No network access.
Unlike verify_pairs.py the published code uses full exact coefficients.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile


def require(ok,message):
    if not ok:
        raise ValueError(message)


def main():
    with ZipFile(Path(__file__).with_name("paircap_supplement.zip")) as z:
        checker=z.read("checker2/ref4_verify_m.py")
        data=z.read("certificate/k6d12_a.json")
    require(sha256(checker).hexdigest()=="57979ffd59dc8705be1c3e1c85462e27e0f2f4f6599be2dbf019b83788343f1f","checker hash")
    require(sha256(data).hexdigest()=="67af11d407c37d4b313a54a0c0342791b4ea62aee8db3d76304667597416d6d0","A hash")
    # Replace only the input file read. The upstream main driver is skipped.
    source=checker.decode().replace("json.load(open(sys.argv[1]))","json.loads(pinned_data)")
    lib={"__name__":"published_checker","pinned_data":data}
    old=sys.argv
    try:
        sys.argv=["ref4_verify_m.py","k6d12_a.json"]
        exec(compile(source,"checked_archive/checker2/ref4_verify_m.py","exec"),lib)
    finally:
        sys.argv=old
    require(lib["ok_psd"] and lib["ok_count"],"certificate data")
    require(Q("-0.373200")<lib["count"]<Q("-0.373199"),"count")
    pp=(-Q(40001,80000),Q(40001,80000))
    pu=(-Q(80001,160000),Q(80001,160000))
    uu=(-Q(1),Q(1,2))
    def test(name,p,box):
        result=lib["cover"](lib["neg"](p),box,lib["DET"] if len(box)==3 else None)
        print(name,lib["fmt"](result),flush=True)
        require(result[0],name)
    for kind,edge in zip(["PP","PU","UU"],[pp,pu,uu]):
        test(kind,lib["Hun"](*kind),[edge])
    for kind,box in zip(["PPP","PPU","PUU","UUU"],[[pp]*3,[pp,pu,pu],[pu,pu,uu],[uu]*3]):
        poly=lib["Phi"](kind)
        if kind.startswith("PP"):
            terms={}
            for (i,j,k),v in poly.items():
                terms[j+k,]=terms.get((j+k,),0)+(-1)**(i+k)*v
            test(kind+" slice",terms,[box[1]])
        test(kind,poly,box)
    print("ACCEPT enlarged PP and PU intervals, all signs checked by published checker 2.")


if __name__=="__main__":
    main()
