"""Preconditioned relinearization of a dual displacement. Discovery only."""
from gradient import *
def change_den(C,move):
    g=move[1]
    wsum=scalar_table(g[idx],0,1)
    return C.state.d[C.ix]+C.m.F@wsum
def reproject(C,x0,eta,d,limit=11,tol=3e-12):
    m=C.m;P=C.active
    b=C.b+m.predict(x0)[0]
    qprev=energy(m,x0)
    log('project',eta,'start',round(beta_norm(x0),5),'max',round(max((b+qprev)/d)*1e6,2))
    for step in range(limit):
        C.d=P.d=d
        alpha,obj,cost=P.solve(b+qprev,eta,verbose=step==0)
        adjust=m.move(-alpha)
        move=add(x0,adjust)
        q=energy(m,move)
        d=change_den(C,move)
        y=alpha/eta
        pred=(b-C.K@alpha+q)/d
        residual=max(abs(q-qprev))
        log(step,'use',sum(P.active),cost,'max/avg µ',round(max(pred)*1e6,9),round((d*y)@pred*1e6,9),'norm',round(beta_norm(move),5),'correction',round(beta_norm(adjust),5),'res',round(residual*1e6,10))
        if residual<tol:break
        if not beta_norm(move)<9.5 or step>=5 and max(pred)>2.e-4:return
        qprev=q
    C.d=d
    return move,y,pred
def run(inp,stem,steps,eta=14500,repeat=7,base='trial',prefix='inv'):
    C,y,init=start(inp,base,prefix)
    z=C.state
    m=C.m
    log('direction',beta_norm(init),'dual norm',np.linalg.norm(y),'active',np.count_nonzero(m.h))
    G=m.move(y)
    for st in steps:
        if st<0:
            V=z.V
        else:V=[u+init[0][i] for i,u in enumerate(z.V)]
        try:delta=precondition(m,V,y,abs(st),C.weights,wd=C.weights[-1])
        except linalg.LinAlgError as e:log(str(e));continue
        pt=delta if st<0 else add(init,delta)
        target=add(pt,G,eta)
        log('step',st,'beta',beta_norm(delta),'delta degree',np.linalg.norm(delta[1]),'end',beta_norm(pt))
        for rep in range(repeat):
            d=change_den(C,pt)
            res=reproject(C,target,eta,d,limit=14)
            if res is None or max(res[2])>=0:break
            bad=diagnose(C,stem+str(st),res)
            if not len(bad) or len(bad)>280:break
            C.extend(bad,res[1])
if __name__=='__main__':run(sys.argv[1],sys.argv[2],list(map(int,sys.argv[4:])),int(sys.argv[3]))
