"""Generate explicit charts for all maximal feasible split patterns on A--O."""
from mono import *
import gzip

def main():
    Y=list(it.product(*(range(b+1) for b in BETA)))
    C=limits(unary(range(7))[0],Y)
    ans={}
    t=time.monotonic()
    P=set(range(7))
    positive=[];negative=[]
    for k in range(5):
        for S in it.combinations(range(7),k):
            if any(b<=set(S) for b in negative):continue
            if k<4:continue
            X,d=unary(S)
            Z=[]
            ok=sat(X,C,d,export=Z)
            if ok:positive.append((set(S),Z))
            else:negative.append(set(S))
            print(S,ok,round(time.monotonic()-t,2),flush=True)
    for k in [3,2,1,0]:
        for S in it.combinations(range(7),k):
            if any(set(S)<=b for b,_ in positive):continue
            X,d=unary(S)
            Z=[]
            ok=sat(X,C,d,export=Z)
            if ok:positive.append((set(S),Z))
            else:negative.append(set(S))
            print(S,ok,round(time.monotonic()-t,2),flush=True)
    for S,Z in positive:
        ans[''.join(map(str,sorted(S)))]=[''.join(map(str,y)) for y in Z]
    print('maximal',list(ans),flush=True)
    print('minimal negatives',[sorted(S) for S in negative if not any(T<S for T in negative)],flush=True)
    Path('certificates/interval_charts.json.gz').write_bytes(gzip.compress(json.dumps(ans,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':main()
