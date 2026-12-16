"""Separate replay of degrees.cert with exact, unbounded Python integers.

No import from the LP or Rust code. The scalar support function is evaluated
directly on admissible vertices and single units of excess edge weight.
"""
import sys
from collections import Counter
from functools import lru_cache

def require(cond,msg='invalid certificate'):
    if not cond:raise ValueError(msg)
def numbers(path):
    prices=[]
    used=set()
    labels={}
    for line in open(path):
        tag,*rest=line.split()
        row=tuple(map(int,rest))
        if tag=='W':
            require(len(row)>=29 and min(row[8:])>=0,'bad multipliers')
            prices.append(row)
        else:
            require(tag=='P')
            r,p,z,i=row
            require((r,p,z) not in labels,'repeated label')
            require(-1<=i<len(prices),'no proof')
            if i>=0:
                require(len(prices[i])==29+z)
                used.add(i)
            labels[r,p,z]=prices[i] if i>=0 else None
    require(len(used)==len(prices),'unused multipliers')
    return labels

def candidates(r,p,z,group,w):
    q=r-p
    # Summation by parts for j=1,...,z.
    aw=w[23:23+z]
    prefix=[0];moment=[0]
    for k,c in enumerate(aw,1):
        prefix.append(prefix[-1]+c);moment.append(moment[-1]+k*c)
    def spread(s,h):
        rhs=z*(s//2-int(group>=2))+(h if group==3 else 0)
        if rhs<0 or rhs>z*s:return None
        if s==0:return 0
        cut=rhs//s
        return s*(moment[cut]-moment[h])-s*h*(prefix[-1]-prefix[h])+rhs*(prefix[-1]-prefix[cut])
    none,flow,match,redmatch,bluematch,weighted=w[-6:]
    if group==4:
        same=w[13]-2*w[14]-8*w[2]+2*w[17]-2*w[18]
        opposite=w[13]-2*w[14]+8*w[2]-2*w[17]+2*w[18]-w[15]-w[16]-match-weighted
        yield 0
        yield same
        yield opposite-w[9]-w[10]-w[19]-w[20]-redmatch
        yield opposite-w[11]-w[12]-w[21]-w[22]-bluematch
        return
    if group==3:
        for s in range(0,min(16,r)+1,2):
            for h in range(z+1):
                if not s and h!=z:continue
                # At a regular vertex the number of red contacts of sign -
                # must belong to the intersection of four closed intervals.
                diff=p-(r+s)//2
                if max(h,diff,(r-22+diff+1)//2)>min(p-z+h,q+diff,(22+diff)//2):continue
                mass=spread(s,h)
                if mass is None:continue
                value=s*w[0]+s*s*w[2]+h*w[3]+h*(h-1)*w[6]+s*h*w[7]+mass
                if not s:value-=w[8]
                if s and not h:value+=(weighted+flow)*s-none
                yield value
        return

    neg=group!=2
    count=p if neg else q
    opposite=r-count
    for s in ([0] if group==0 else range(2,min(18,r)+1,2)):
        diff=count-(r+s)//2
        # Vary T (same sign), determine O and h, then vary L.
        lo=max(0,diff,(r-24+diff+1)//2)
        hi=min(count-1,diff+opposite,(21+diff)//2)
        if lo>hi:continue
        for l in range(max(0,s-14),min(s,4)+1,2):
            b=s-l
            maxsq=max(x+4*y+9*t for x in range(b+1) for y in range((b-x)//2+1)
                      for t in [(b-x-2*y)//3] if x+2*y+3*t==b)
            maxsq=min(maxsq,{10:20,12:22,14:18}.get(b,maxsq))
            for t in range(lo,hi+1):
                o=t-diff
                need=max(o,5*diff-19)
                preliminary=(r+3*s+l)//2-6+int(l==2 and o>0)+min(b//2,opposite-o)
                if need>preliminary:continue
                twin=l==2 and not (group==1 and z and s==2) and 5*diff-7<=preliminary
                kk=min(maxsq+l+2*twin,r-12+s-2*l)
                if kk<s:continue
                least=need+6-(r+l+kk)//2
                high_sum=opposite-o-(count-1-t)
                gross=18+(kk+3*l)//2+o-2*s
                number=(w[0]-w[13]+w[14])*s+w[1]*o+w[2]*s*(s+2)-w[18]*least
                # z_u counts Z in lower-colour neighbourhood.
                zl=z-int(group==0)
                for zu in range(zl+1):
                    zv=zl-zu
                    if neg:
                        if zu>t or zv>count-1-t:continue
                        h=zu;u=o;v=opposite-u
                    else:
                        if zu>o or zv>opposite-o:continue
                        h=zv;u=o-zu;v=opposite-o-zv
                    if (l==4 and zu>17) or (b==12 and zv>16) or (b==14 and zv>11):continue
                    mass=spread(s,h)
                    if mass is None:continue
                    low2=int(twin and u!=0)
                    high2=min(v,b//2,2 if b==14 else 4)
                    x=min(l,u+low2);y=min(b,v+high2)
                    top=gross
                    if b==14:
                        top=min(top,(gross-high_sum-11+2*x)//3,(gross-2*high_sum-14+x)//2)
                    if b==12:
                        top=min(top,gross-high_sum-7,(gross-high_sum-4+x)//2)
                    if top<max(-s,least) or least>x+y:continue
                    budget=min(x+y,(top+s)//2)
                    value=number+h*(w[3]+w[6]*(h-1)+w[7]*s)+mass+top*w[17]
                    if neg:
                        value+=h*w[4]+x*w[9]+y*w[11]+budget*w[15]
                        value+=low2*w[19]+min(l,u)*w[20]+min(b,v)*w[21]+high2*w[22]
                    else:
                        value+=h*w[5]+y*w[10]+x*w[12]+budget*w[16]
                        value+=min(b,v)*w[19]+high2*w[20]+low2*w[21]+min(l,u)*w[22]
                    if group==0:value+=o*(2*w[7]-w[5])-t*w[4]-h*w[6]
                    isolated=not h and s>0
                    if isolated:value+=flow*(min(s,11) if z>=14 else s)-none
                    if group==2 and s==2:value-=2*(flow+weighted)
                    if neg and isolated:value+=budget*(match+weighted)+x*redmatch+y*bluematch
                    if group==2:
                        if s>2:value+=budget*match+y*redmatch+x*bluematch
                        value+=weighted*(s if isolated else budget)
                    yield value

def audit(r,p,z,record):
    sizes=(z,p-z,r-p,45-r,r*3//2)
    total=0
    w=record or (0,)*(29+z)
    for j in (0,1,2,3,4):
        if not sizes[j]:continue
        values=candidates(r,p,z,j,w)
        if record is None:
            if next(values,None) is None:return 0
        else:
            total+=sizes[j]*max(values)
    require(record is not None,'unsupported emptiness')
    P=45 if z==0 else 21 if z==1 else 10 if z<=11 else 1 if z<=22 else 0
    R=1 if z>15 else 2 if z==15 else 4 if z==14 else 45
    rhs=3*r*w[0]+p*(r-p)*w[1]+(48*r-(r-2*p)**2)*w[2]+21*z*w[3]
    rhs+=9*z*(z-1)*w[6]+(2*r-24)*z*w[7]-P*w[8]-3*r//2*w[13]-R*w[-6]
    require(total<rhs,f'bad gap at {r,p,z} with score {total} and target {rhs}')
    return rhs-total

def main(path):
    labels=numbers(path);checked=Counter();least=None
    # Iterate over all two-class counts and identify complements only at z=0.
    wanted={(r,p if z else max(p,r-p),z)
            for r in range(2,46,2) for p in range(r+1) for z in range(p+1)}
    require(set(labels)==wanted and len(wanted)==8118,'cover')
    for r,p,z in sorted(wanted):
        g=audit(r,p,z,labels[r,p,z])
        checked[g>0]+=1
        if g:least=g if least is None else min(least,g)
        if sum(checked.values())%1000==0:print(r,p,z,checked,flush=True)
    print('VERIFIED',checked[False],'empty cases',checked[True],'positive margins, smallest',least)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else 'degrees.cert')
