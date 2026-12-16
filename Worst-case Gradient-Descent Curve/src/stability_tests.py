"""Exact checks of Appendix A, including nonzero deficits at algebraic switches.

All inequalities tested below are between elements of ordered real fields.
No evaluation of square roots or use of floating point is needed.
"""
from fractions import Fraction as Q
import json
from pathlib import Path

from algebraic import Root, decode
from certificate import history
from comparison_tests import gradient
from stress import dot, add, scale
from target import branches, objective, trajectory


def sub(x,y):
    return add(x,y,-1)


def square(x):
    return dot(x,x)


def load(path):
    rec=json.loads(Path(path).read_text())
    root=Root(**rec["root"]) if rec["root"] else None
    return (rec["n"],)+tuple(decode(root,rec[key]) for key in
            ("h","kappa","p_aux","H_aux"))


def check(case, general):
    n,h,k,q,H=case
    p,r,t=1-k*h,h-1,H-1
    a,c=branches(n,h,k)
    rate=max(a,c)
    tie=a==c
    lam=history(n,q,t)[0]
    omega=min(lam.values())*(q+r)/(q+t)
    assert omega>0 and q>=p and t>=r and q>t>0
    b=p+r
    X,E,F=[],[],[]
    x=[Q(4,5),Q(3,5)]
    dirs=[([Q(3),Q(-1)],Q(0)),([Q(2),Q(1)],Q(1,2)),
          ([Q(1),Q(3)],Q(1,3)),([Q(-1),Q(2)],Q(1,7))]
    nu=(1+k)/2
    if nu*h==1:
        nu=(2+k)/3
    tau=x[0]*a if a>=c else None
    for _ in range(n+1):
        if general:
            f,e,_=gradient(x,k,dirs)
        else:
            f0,e0=objective(x[0],k,tau)
            e=[e0,nu*x[1]]
            f=f0+nu*x[1]**2/2
        X.append(x)
        E.append(e)
        F.append(f)
        x=add(x,e,-h)
    delta=1-square(E[n])/rate**2
    assert delta>0
    term=square(sub(X[n],E[n]))
    if not general:
        assert delta==Q(9,25)*(1-(nu/rate)**2*(1-h*nu)**(2*n))
        assert term==Q(9,25)*(1-nu)**2*(1-h*nu)**(2*n)>0

    def aux(i,j):
        dx,de=sub(X[i],X[j]),sub(E[i],E[j])
        return (2*h*(F[i]-F[j]-dot(E[j],dx))-(1-q)*square(dx)
                -square(add(scale(h,de),dx,q-1))/(q+t))

    slacks={(i,j):aux(i,j) for i in range(n+1) for j in range(n+1)}
    assert min(slacks.values())>=0
    assert term/q**n+omega*sum(slacks.values())/h<=delta
    if tie:
        assert (p,r)==(q,t)
        eps2=(1-k)*delta/omega
        v=[add(E[i+1],E[i],r) for i in range(n)]
        u=[sub(scale(p,E[i]),E[i+1]) for i in range(n)]
        for i in range(n):
            for j in range(n):
                cross=dot(v[i],u[j])
                assert 2*h*h*cross==b*(slacks[i,j+1]+slacks[i+1,j]
                                      -slacks[i,j]-slacks[i+1,j+1])
                assert abs(cross)<=eps2
            if i:
                err=sub(v[i],scale(p,v[i-1]))
                assert err==scale(-1,add(u[i],u[i-1],r))
                assert square(err)<=4*eps2
        if square(v[0])<=eps2:
            V,U=scale(Q(0),v[0]),u[0]
        else:
            V,U=v[0],add(u[0],v[0],-dot(v[0],u[0])/square(v[0]))
        assert dot(V,U)==0
        W=[scale(1/b,add(scale(p**i,V),U,(-r)**i)) for i in range(n+1)]
        for i in range(n+1):
            assert square(sub(E[i],W[i]))<=(2*i+1/b)**2*eps2
        err2=(2*n+1/b)**2*eps2
    else:
        rho=p if a>c else -r
        chi=h*omega*((q-p)+(t-r))/(b*(q+t))
        assert chi>0
        assert chi*sum(square(add(E[i+1],E[i],-rho)) for i in range(n))<=delta
        W=[scale(rho**i,E[0]) for i in range(n+1)]
        err2=n*delta/chi
    # Position recovery. Use (a+b)^2 <= 2a^2+2b^2 to avoid square roots.
    y=W[n]
    for i in reversed(range(n+1)):
        if i<n:
            y=add(y,W[i],h)
        assert square(sub(E[i],W[i]))<=err2
        assert square(sub(X[i],y))<=2*(q**n*delta+(1+h*n)**2*err2)
    assert square(W[n])==rate**2*square(y)
    return "tie" if tie else ("progress" if a>c else "oscillation")


def crossing():
    # The best constant diverges on BOTH sides of the (rational) switch.
    n,k,H=2,Q(3,8),Q(4,3)
    trials=0
    for bits in (10,16,24,32,48,64,96,128):
        gap=Q(1,2**bits)
        for sign in (-1,1):
            h=H+sign*gap
            p,r=1-k*h,h-1
            P,C=branches(n,h,k)
            data=trajectory(n,h,k,None if sign<0 else P)
            rho=p if sign<0 else -r
            delta=1-(data[-1][2]/max(P,C))**2
            mismatch=abs(data[1][2]-rho*data[0][2])
            assert mismatch==(p+r)*data[0][2]>0 and delta>0
            scaled=gap*(mismatch/(1+abs(rho)))**2/delta
            assert Q(1,1000)<scaled<1
            trials+=1
    return trials


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    stats={"progress":0,"tie":0,"oscillation":0}
    folder=Path("results/certificates")
    files=sorted(folder.glob("*.json"))
    for path in files:
        for general in (False,True):
            key=check(load(path),general)
            stats[key]+=1
        print(path.stem,key,flush=True)
    assert len(files)==33
    report=dict(trajectories=stats,switch_limits=crossing(),sharpness_examples=len(files))
    print(report)
    Path("results/stability.json").write_text(json.dumps(report,indent=2)+"\n")
