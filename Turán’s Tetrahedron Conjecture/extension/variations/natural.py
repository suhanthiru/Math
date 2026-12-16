"""Shift along a dual preconditioned direction, then project with the tangent kernel."""
from sweep import *
def add(a,b,s=1):
    return ({j:a[0][j]+s*v for j,v in b[0].items()},a[1]+s*b[1])
def scale(a,s):
    return ({j:s*v for j,v in a[0].items()},s*a[1])
def energy(m,change):
    J,w=change
    return sum(b.quad(J[i],J[i]) for i,b in m.m.items())
def precondition(m,V,wdual,step,weights,wd=0.):
    out={}
    for i,a in m.m.items():
        n=a.a.n
        B=(a.A.T@wdual).reshape(n,n)
        fac=step*weights[a.a.k//2]
        if not fac:
            out[i]=np.zeros_like(V[i]);continue
        M=2*fac*B
        use=np.flatnonzero(np.max(abs(M),axis=0)>1.e-17)
        y=np.zeros_like(V[i])
        H=M[np.ix_(use,use)]
        H.flat[::len(H)+1]+=1
        L=linalg.cho_factor(H,overwrite_a=True,check_finite=False)
        y[use]=linalg.cho_solve(L,V[i][use],check_finite=False)-V[i][use]
        out[i]=y
    return out,-wd*step*(m.weights.T@wdual)
def project(C,x0,eta,maxiter=7,verbose=False):
    m=C.m;P=C.active
    lin,q=m.predict(x0)
    b=C.b+lin
    log('project',eta,'pre μ',(lin+q).min()*1e6,(lin+q).max()*1e6,'norm',beta_norm(x0))
    for step in range(maxiter):
        alpha,obj,cost=P.solve(b+q,eta,verbose=verbose and step==0)
        adjust=m.move(-alpha)
        move=add(x0,adjust)
        q1=energy(m,move)
        y=alpha/eta
        pred=(b-C.K@alpha+q1)/C.d
        dif=abs(q1-q).max()
        log(step,'use',sum(P.active),cost,'max/mean µ',round(max(pred)*1e6,8),round((C.d*y)@pred*1e6,8),'dist',round(beta_norm(move),5),round(beta_norm(adjust),5),'res',round(dif*1e6,10))
        if dif<5.e-12:break
        if not beta_norm(move)<1.0 or (step>1 and dif>2.e-4):return None
        q=q1
    return move,y,pred
def check(C,name,res,prev=0):
    if not res:return
    move,y,pred=res
    if max(pred)>prev:return
    s=C.state
    log('checking full census',name)
    r=full_loss(s.atlas,s.V,move,s.h,s.n,s.d,C.t)/s.d
    loose=np.where(r[s.order[C.n:]]>max(pred)+1.e-11)[0]+C.n
    log('preliminary',C.t+max(r),'peak rank',np.argmax(r[s.order]),'err',max(abs(r[C.ix]-pred)),'external',len(loose),'examples',loose[:8])
    if max(r)<prev or len(loose)<100:
        s.save(name,C.m,move)
        np.savez(name+'.npz',alpha=y,h=C.m.h,t=C.t,r=r)
    return max(r)
def driver(name,start,steps):
    z=State()
    C=Cached(z,[.05,.5,1.,.2])
    x=np.load(start+'.npz')
    y0=x['alpha']
    assert np.array_equal(x['h'],C.m.h)
    C.active.active=y0>1.e-11
    for step in steps:
        log('step',step)
        x0=precondition(C.m,z.V,y0,step,[.1,1,1],.1)
        lin,q=C.m.predict(x0)
        log('direction μ before projection',round(1.e6*y0@lin,6),round(1.e6*y0@q,6),'norm',beta_norm(x0))
        r=project(C,x0,max(120.,step*.14))
        check(C,name+str(step),r)
if __name__=='__main__':driver(sys.argv[1],sys.argv[2],list(map(int,sys.argv[3:])))
