import ast,sys,collections
from itertools import combinations
from pathlib import Path
dot=lambda x,y:(x&y).bit_count()%2
ix=range(1,16)
masks=[[sum(1<<(16*u+a)for u in ix for a in range(16)if dot(a,r)+2*dot(u,r)==k)for k in range(4)]for r in range(16)]
pts=[sum(1<<p for p in ix if dot(p,r))for r in range(16)]
def init():
 out=[]
 for S in combinations(ix,8):
    m=sum(1<<p for p in S)
    h=[(p&m).bit_count()for p in pts]
    if min(h[1:])<3:continue
    forbid=0
    for u in S:
        if any((u^a) in S for a in S):forbid|=65535<<(16*u)
    for x in S:
        low=sorted((h[r]-dot(r,x),dot(r,x),r)for r in ix if h[r]-dot(r,x)<4)
        out.append((m,x,low,forbid))
 assert len(out)==27000
 return out
def run(v,s):
 k,j,n,p,c,l=s.split(' ',5);z=ast.literal_eval(l)
 chk={(e,t,r):sum(masks[r][q]for q in range(4)if z[r][q+t*4]<=e)for r in ix for e in (2,3)for t in (0,1)}
 count=collections.Counter();d=collections.Counter();no=0;bad=0;fi=0
 with open('jd'+k+'_'+j+'.txt','w')as f:
    for S,x,low,forbid in v:
        mask=-1
        for t in low:
            mask&=chk[t]
            if not mask:break
        if not mask:continue
        no+=1;fi+=mask.bit_count();mask&=~forbid
        if not mask:continue
        bad+=1
        q=sum(n==2 for n,_,_ in low)
        count[q]+=mask.bit_count();d[q]+=1
        print(S,x,hex(mask),file=f)
 print(k,j,n,p,c,'n2forms',sum(2 in w for w in z),'bare',no,fi,'left',bad,dict(d),dict(count),flush=True)
if __name__=='__main__':
 v=init()
 for s in Path('jordan.log').read_text(encoding='utf-8-sig').splitlines():
    if s:run(v,s)
