from roots import *
import sys
prices=list(map(float,sys.argv[1:])) or [1,2,3,5,9]
for i,g in enumerate(read()):
    m=Cuts(g)
    # Opposite sign is not present in this special calculation.
    m.ineq(m.pos,0)
    r=[]
    for mu in prices:
        val=m.solve(m.e+mu*m.a,27)
        r.append([val[j] for j in [0,2,3,1]])
    print(i,r,flush=True)
