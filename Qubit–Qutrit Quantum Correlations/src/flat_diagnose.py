"""Reconstruct a relaxed one-ray optimizer. Compare the losses it used to
stronger tests. These numbers concern auxiliary inequalities, not G."""
import json
import numpy as np
from flat_odd import *
from flat_fisher import basis
from coherence_relax import mean, ff,T

def recover(row):
    B,x,z=parameter(np.array(row["v"]))
    g=matrices1(B,x,z,row['model'],row['kind']=='real')
    w=row['alpha']
    A,S,D=g["op"]
    m=g["met"]+(1.-w)*A+w*S+row['mix']*D
    a=np.linalg.inv(m[1:,1:])
    h=-a@m[1:,0]
    y,t,f=secular(g['V']-a+2.e-13*np.eye(len(h)),h,g["J"])
    u=np.r_[1.,h+a@f]
    F=np.einsum('i,ijk->jk',f,g['F'])
    K=np.einsum('i,ijk->jk',u,g["K"])
    H=(g['p']@x)*B+(x[0]-x[1])*K
    norm=g['delta']**2*g['A']*row['e']
    return (B,H,K,F,x,z,g,norm,u)

def compare(row):
    B,H,K,F,x,z,g,norm,u=recover(row)
    l0=row["loss"]/row['e']
    P,T0=(B+H)/2,(B-H)/2
    def ent(m):
        y=eigh(m)[0]
        return np.sum(y*np.log(y))
    U=basis(F)
    p=g["p"]
    R=np.diag(adj(U)@B@U).real
    f=np.diag(adj(U)@H@U).real/R
    # Account for the optimal *single* affine score as well as full table.
    al=np.trace(B@(F@F)).real-np.trace(B@F).real**2
    var=(f*f)@R-(p@x)**2
    xloss=2*(ent(P)+ent(T0)-ent(B)-R@ff(f*f)+np.log(2))/norm
    a,V=eigh(P);b,W=eigh(T0)
    s=np.array([adj(V)@E@W for E in [np.diag([1.,0.,0.]),np.diag([0.,1.,1.])]]).reshape(2,9)
    G=((s.conj()*mean(a,b).ravel())@s.T)*2
    c=np.linalg.solve(G,p*z)
    req=np.vdot(p*z,c).real
    C=V@(mean(a,b)*(c@s).reshape(3,3))@adj(W)
    actual=(req-p@(abs(z)**2*T(x*x)))/norm
    t,h=np.polynomial.legendre.leggauss(48)
    a,V=eigh(B)
    Z=adj(V)@K@V
    M=((a+a[:,None])/2)
    full=half=both=maxha=lower=0.
    # integrated odd tests
    for j,w in zip((1+t)/2,h/2):
        d=np.diag((z/(1-j*j*x*x))[[0,1,1]])
        X=np.diag(x[[0,1,1]])
        Y=P@(I-X)@d-(I+X)@d@T0
        U0=adj(V)@Y@V
        y1=(U0+adj(U0))/2
        y2=(U0-adj(U0))/2
        h0=np.sum(abs(y1)**2/M)
        h1=np.sum(abs(y2)**2/M)
        maxha+=w*j*j*max(h0,h1)/norm
        Xh,Uh=eigh(P);Xk,Uk=eigh(T0)
        full+=w*j*j*np.sum(abs(adj(Uh)@Y@Uk)**2/(Xh[:,None]+Xk))/norm
        both+=w*j*j*sum(np.vdot(y,np.linalg.solve(G0,y)).real for y,G0 in [
            (Y[1:,0],P[1:,1:]+I[1:,1:]*T0[0,0]),(Y[0,1:].conj(),T0[1:,1:]+I[1:,1:]*P[0,0])])/norm
        lower+=w*j*j*sum(np.vdot(y,np.linalg.solve(G0,y)).real for y,G0 in [
            (Y[1:,0],B[1:,1:]+I[1:,1:]*T0[0,0]),(Y[0,1:].conj(),B[1:,1:]+I[1:,1:]*P[0,0])])/norm
        half+=w*j*j*max(h0,.5*(h0+h1))/norm
    def revkept(Y):
        M=np.diag([1.,0.,0.])-p[0]*I
        a,U=eigh(B)
        C=U@(mean(a,a)*(adj(U)@M@U))@adj(U)
        Q=(p[0]*(1.-p[0])-np.vdot(C,M).real)/(p.prod())
        return Q
    G=np.block([[P,C],[adj(C),T0]])
    return dict(main=row["ratio"],loss=l0,entropy=xloss,affine=al*g['delta']**2/var,
                odd=row["ratio"]-l0,full=full,exact=actual,maxha=maxha,half=half,both=both,
                lower=lower,rx=f,pr=R,F=F,K=K,B=B,H=H,
                spec=eigh(G)[0],alpha=row['alpha'])

def main():
    for name in ("flat-odd","flat-cut","flat-reverse"):
        data=[json.loads(l) for l in open("results/"+name+".jsonl") if '"log"' in l]
        for t in set(r.get('cut',1.) for r in data):
            f=[v for v in data if v.get('cut',1.)==t]
            row=min(f,key=lambda y:y['ratio'])
            y=compare(row)
            print(name,t,row["kind"],row["sq"] if "sq" in row else 'all')
            print({k:float(round(v,6)) for k,v in y.items() if np.isscalar(v)})
            print('prob',y['pr'],'x',y['rx'],'z',row['z'])
            if name=='flat-reverse' and t==.215:
                print(y)
if __name__=="__main__":main()
