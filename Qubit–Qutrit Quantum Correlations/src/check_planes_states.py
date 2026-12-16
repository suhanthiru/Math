"""Numerical cross-checks of both POVM reductions and of the completion.
Random complex planes, sharp limits, and calibrated binary POVMs. These
are falsification tests only. See check_planes.py and .rs for the proof.
"""
import numpy as np
from cqc import I2,X,Y,Z,reduce,MI,S,fourier,gram,random_vec,proj
from check_oblique_states import hessian, lower,equal, k
from collections import Counter

def tr(A,B):
    return np.vdot(A,B).real

def povm(U,W):
    return np.stack([proj(v) for v in (U.conj().T@W).T])

def sharp(G):
    v,U=np.linalg.eigh(G)
    return povm(I2,U)

def corr(r,X):
    return (np.kron(X,I2)@r).reshape(2,2,2,2).trace(axis1=0,axis2=2)

def measure(H,B,M):
    p=np.array([tr(B,m) for m in M])
    h=np.array([tr(H,m) for m in M])
    return p,h,MI(np.stack([p+h,p-h])/2)

def score(r,axis,M,B,S0):
    H=corr(r,axis)
    p,h,info=measure(H,B,M)
    f=h/p
    x=sum(h)
    K=H-x*B
    var=p@((f-x)**2)
    T=hessian(K,B)
    ell=T-var
    loss=S0-info-sum(((1+i*x)/2)*S((B+i*H)/(1+i*x)) for i in [1,-1])
    lower(2*loss,ell,'Holevo')
    F=sum(q*m for q,m in zip(f,M))
    E=F.trace().real/2
    L=np.linalg.norm(F-E*I2)/np.sqrt(2.)
    v=(f-E)/L
    F=sum(q*m for q,m in zip(v,M))
    N=sum(q*q*m for q,m in zip(v,M))-F@F
    d=N.trace().real/2
    lower(np.linalg.eigvalsh(N)[0],0,'noise')
    equal(tr(F,F)/2,1.,'normalization')
    equal(tr(F,K)**2/(1-tr(F,B)**2+tr(N,B)),var,'regression')
    lower(ell,min(d,.55)/(2+min(d,.55))*T,'uniform bound')
    sharp_info=measure(H,B,sharp(F))[2]
    lower(sharp_info,info,'sharp')
    return F,N,d,H,var,ell,info,sharp_info,loss

def weak(q,r,B,data):
    F,N,_,H,var,ell,_,_,loss=r
    D=np.linalg.eigh(q[0])[1][:,::-1].astype(complex)
    A=D.conj().T@B@D
    if A[0,1]!=0:
        D[:,1]*=np.conj(A[0,1]/abs(A[0,1]))
    def rotate(K):
        return D.conj().T@K@D
    A=rotate(B)
    K=rotate(H)
    H0=rotate(q[3])
    S=rotate(F)
    if S[0,0].real<0:S=-S
    c=S[0,0].real
    p=A.diagonal().real
    X=K.diagonal().real/p
    Z=H0.diagonal().real/p
    d=p[0]-p[1]
    t=4*p[0]*p[1]
    t0=np.sqrt(t)
    b=2*A[0,1].real/t0
    m=1-b*b
    P=(X[0]-X[1])/2
    e0=2*(K[0,1]-A[0,1]*X.mean())/t0
    # e0 = P*eta. Keep this scaled quantity near constant lists.
    l=S[0,1].real/c
    j=S[0,1].imag/c
    u=tr(B,N)/c**2
    v=np.hypot(l,j)
    lower(u,t*m*(4+t*m)*(8-v*v)/128,'off-angle')
    e=t0-d*b*l
    h=e0.real
    y=e0.imag
    V=t*P*P
    s=1-t*m
    equal(var,t*(e*P+l*h+j*y)**2/(e**2+m*l*l+j*j+u),'denominator')
    C=sum(s**i/(2*i+3) for i in range(6)) if d*d<9/64 else 1/3
    bound=V+t*(h*h/m+y*y+C*((P*b-d*h)**2+s*y*y))-var
    lower(ell,bound,'Fisher projection')
    a,g=(.04,.216) if d*d<9/64 else (0.,.215)
    w=1+m*(a+C*d*d)
    T=1+C*s+a
    J=C*b*b*(1+m*a)-g*w
    L=C*d*d+a*m*(C*d*d*b**4+m*(1+C*b*b))-g*(w*d*d*b*b+m*m*(C*d*d+a))
    U=e*e+m*(1-1/w)*l*l+(1-1/T)*j*j+u
    H=J+w
    minimum=H/w-(e+m*C*d*b*l/w)**2/U
    W=t*J-2*(J+C*m)*d*b*t0*l+L*l*l+H*((1-1/T)*j*j+u)
    equal(W/(U*w),minimum,'completed expression')
    lower(minimum,0.,'minimum sign')
    lower(bound+t*a*abs(e0)**2-g*V,V*minimum,'attainment lower bound')
    cost=2*(sum(q*k(x,z) for q,x,z in zip(p,X,Z))-k(p@X,p@Z))
    if cost<0:data['negative cost']+=1
    if cost+ell<0:data['negative with loss']+=1
    lower(cost,-.215*V,'directional')

def run(count=2400,seed=25487):
    rng=np.random.default_rng(seed)
    data=Counter()
    for i in range(count):
        G=gram(random_vec(rng,(4,1+i%7)))
        tau=10**rng.uniform(-5,-.5)
        r=(1-tau)*G+tau*np.eye(4)/4
        A,B=reduce(r)
        sb=S(B)
        info=S(A)+sb-S(r)
        if i%5==0:
            # Extremal noise product, including c very close to 1.
            c=rng.uniform(1/3,1) if i%10==0 else rng.uniform(.961,1)
            a=rng.uniform(1.,9*c*c)
            d,e=(a-1)/4,(9*c*c/a-1)/4
            F=c*Z+np.sqrt(1-c*c)*Y
            Q=np.stack([(I2+s*Z/np.sqrt(1+d))/2 for s in [-1,1]])
            R=np.stack([(I2+s*F/np.sqrt(1+e))/2 for s in [-1,1]])
        else:
            if i%5==1:
                U=np.array([[1,0],[0,1/np.sqrt(2)],[0,1/np.sqrt(2)]],complex)
                U=U+10.**rng.uniform(-4,-1)*random_vec(rng,(3,2))
            else:
                U=random_vec(rng,(3,2))
            U=np.linalg.qr(U)[0]
            Q=povm(U,np.eye(3))
            R=povm(U,fourier(3))
        trmap=np.stack([[tr(a,m)/np.sqrt(2*m.trace().real) for a in [X,Y,Z]]
                    for m in [*Q,*R]])
        lower(4/3,np.linalg.norm(trmap,2)**2,'discrimination')
        q=score(r,Z,Q,B,sb)
        v=score(r,X,R,B,sb)
        d,e=q[2],v[2]
        c=abs(tr(q[0],v[0]))/2
        lower((1+4*d)*(1+4*e),9*c*c,'noise product')
        G=info-q[6]-v[6]
        lower(G,0.,'original')
        lower(2*G,max(q[5],v[5])*.9-(q[4]+v[4])*.1,'two sided')
        if c<=1/3:
            lower(info,q[7]+v[7],'two sharp')
            data['two sharp']+=1
        elif c<=.96:
            data['one sharp']+=1
            if d>e:q,v=v,q
            weak(q,v,B,data)
            lower(info,q[7]+v[6],'one sharp')
            if info<q[7]+v[7]:data['two sharp fails']+=1
        else:
            if max(d,e)<.55:
                lower(9.,2/d+2/e,'reciprocal bound')
                data['near parallel, reciprocal']+=1
            else:
                data['near parallel, simple']+=1
    print('seed',seed,'trials',count,dict(data))
if __name__=='__main__':run()
