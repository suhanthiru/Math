"""Check every record including 729 coefficient checks on tangent hits."""
from tangent import *
from struct import iter_unpack
from collections import Counter
from hashlib import sha256
def scan(path):
    data=Path(path).read_bytes()
    assert len(data)>0 and len(data)%128==0
    print(path,len(data)//128,sha256(data).hexdigest())
    hist=Counter();hits=0
    for i,row in enumerate(iter_unpack('<64H',data)):
        p=row[0]
        s=list(zip(row[1::3],row[2::3],row[3::3]))
        hist[p]+=1
        for w in restorations(s,p):
            hits+=1
            save=f'W-candidate-{p}-{i}-{hits}.json'
            obj={"masks":row,"rows":w,"depth1":collision.lift(w,collision.target_mm(),1),"depth2":collision.lift(w,collision.target_mm(),2)}
            Path(save).write_text(json.dumps(obj,indent=1)+'\n')
            print('hit',i,save,flush=True)
    print('tested',hist,'W hits',hits)
if __name__=='__main__':scan(sys.argv[1])
