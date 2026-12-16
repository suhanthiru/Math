from roots import *
for i,g in enumerate(read()):
    if i not in (1,2):continue
    for o in (13,14):
        m=Cuts(g)
        m.ineq(m.pos,o);m.ineq(-m.pos,-o)
        m.ineq(m.neg,o-8);m.ineq(-m.neg,8-o)
        print(i,o,m.solve(m.e,50),flush=True)
        print('eig',np.linalg.eigvalsh(m.q)[:4])
