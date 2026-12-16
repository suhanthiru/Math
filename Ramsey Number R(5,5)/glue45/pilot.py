import sys,time,itertools,random
sys.path.insert(0,'.solver')
from pysat.solvers import Solver
from itertools import combinations as choose
def clauses(line,ra=4,ba=5):
 t,id1,id2,k,i,m,x,y,*data=map(int,line.split())
 a,b=data[:m+x],data[m+x:]
 assert len(b)==m+y
 for col,n in ((1,ra),(0,ba)):
  sgn=-1 if col else 1
  def test(arr,ss):
    return all((arr[i]>>j&1)==col for i,j in choose(ss,2))
  for r in range(min(m,n-2)+1):
   for z in choose(range(m),r):
    if not test(a,z):continue
    for p in range(1,n-r):
     q=n-r-p
     lhs=[aa for aa in choose(range(m,m+x),p) if test(a,z+aa)]
     if not lhs:continue
     rhs=[bb for bb in choose(range(m,m+y),q) if test(b,z+bb)]
     for X in lhs:
      for Y in rhs:
       yield [sgn*((v-m)*y+w-m+1) for v in X for w in Y]
if __name__=='__main__':
 lines=open(sys.argv[3] if len(sys.argv)>3 else 'forced.txt').readlines()
 name=sys.argv[1] if len(sys.argv)>1 else 'g4'
 ix=list(range(len(lines)));random.Random(22).shuffle(ix)
 for j in ix[:int(sys.argv[2])]:
    ln=lines[j];t=time.monotonic()
    cs=list(clauses(ln));s=Solver(name=name,bootstrap_with=cs)
    n=time.monotonic()
    s.conf_budget(100000)
    sat=s.solve_limited()
    print(j,*ln.split()[:8],len(cs),sat,round(n-t,4),round(time.monotonic()-n,4),s.accum_stats()['conflicts'],flush=True)
    s.delete()
