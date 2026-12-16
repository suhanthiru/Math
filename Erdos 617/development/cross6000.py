"""Cross-check of the first uniform bound using rational arithmetic.
Reads just the table and endpoints from cutoff.py. Round only the
chosen rational parameters and the upper approximations to square roots.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from cutoff import BOUNDARIES, TABLE
from fractions import Fraction as F
from math import isqrt

R = F(1,6000)
step = F(1,2000)
w = F(167,1000)
scale = 10**12

def require(p,*args):
    if not p: raise ArithmeticError(args)

def upper(x):
    return F(-(-(x*scale)//1),scale)

def lowerroot(x):
    return F(isqrt(x*scale**2//1),scale)

def trial(g,low,high,params):
    sigma,beta,tau = [F(int(params[i:i+2]),100) for i in (0,2,4)]
    h = 14+g
    a = F(high,1000)
    A = F(765-12*low,1000)
    V = max(F(1,25),a+R)
    paid = g*w
    require(0<beta<=F(1,2) and 0<sigma<F(1,2) and beta*V>R and 0<tau<1)
    def stretch(v):
        b = 1-R-v
        p = 2/(b+lowerroot(b*b-2*a))
        require(1<=p<=2 and p*(b-p*a/2)>=1)
        return p
    P = stretch(V)
    x = P*a
    L = 2*a/(beta*(1-R+lowerroot((1-R)**2-(4+2*beta)*a/beta)))
    require(0<L<=w/beta)
    for l in (L,w/beta):
        require(beta*l*(1-R-(1+beta/2)*l)>=a)
    P2 = stretch(L)
    eta = P-1
    if L>V:
        require((P2-P)*a<=beta*V-R)
        require(P2*a+(1-beta)*L+R<=sigma)
        f = P2/(1-R/(beta*V))
        eta = max(eta,a*f*f/(2*beta*(2-beta))+R*P/2)
    require(eta>=V)
    V3 = max(L,tau,V)
    P3 = stretch(V3)
    x3 = a*P3
    require(x3+max(V,tau)<=sigma)
    require(1-V3-x3/2-R/2>=2*sigma and P3<=1/(2*sigma))
    xi = a*(1/(2*sigma)-1)+R
    lm = xi+sigma
    U0 = 1-a-xi
    c = U0-tau
    require(0<sigma<=c<1)
    J = 1-x-(w+R)/2
    require(J>2*V and J-2*lm>=w)
    C = 1/(J-V)
    count = used = 0
    worst = F(1)
    top = min(F(1),A+R)
    v = (1-P)*A
    while v<top:
        count += 1
        u,v = v,min(v+step,top)
        A0 = max(F(0),u-R,-v/(P-1))
        A1 = min(A,1-paid+v)
        W = 1-paid+v-A0
        H = eta*A1+v
        if A0>A1 or H<0:
            continue
        p = min(W/V,C*(1-paid+v+((eta-V)*A1+v)/V))
        q = min(a*p,beta*A1)
        require(0<=p and 0<=q)
        def bound(Px,Qx):
            require(R*(h+Px)<=F(1,2))
            return (R*(h+Px)**2+max(F(0),Qx-u)**2)/2
        def K(t):
            return bound(p*t,q*t)
        k0 = R*h*(h-1)/2-(1-h*R)*max(F(0),u)+max(u*u,v*v)/2
        kmax = K(1/beta)
        U = min(K(1), (1-beta)*k0+beta*kmax)
        if U<0:continue
        theta = F(1)
        for j in range(6):
            t = max(theta,beta/(1-beta))
            require(1+1/t<=1/beta)
            M = min(K(2), t*K(1+1/t), theta*U+beta*kmax/(1-beta))
            q0 = 1+u-M/(1-R)
            root = lowerroot((1+theta)*U) + F(1,scale)
            require(root*root>=(1+theta)*U)
            if q0<=2*root:break
            theta = min(theta,upper(root/(q0-2*root)))
        B = M-min((1-R)*u,u)
        if B<0:continue
        used += 1
        ex = (1-c)*M/c
        gamma = R+(B+ex)/(2*sigma)
        require((1-gamma)/2>=sigma)
        d = M/(1-R)
        for j in (1,2):
            jj = J-j*lm
            loss = min(W,H/jj)
            pp = j+W/jj
            qq = j*a+min(a*W,w*A1)/jj
            budget = M+ex+bound(pp,qq)
            if j==1:
                for b in (sigma,(1-gamma)/2,c):
                    first = b-loss-w*(b-sigma)/jj
                    second = min(max(b,1-gamma-b),max(tau,U0-b))
                    gap = first*second-budget
                    require(first>0 and second>0 and gap>0,g,low,float(u),j,float(gap))
                    worst = min(worst,gap)
            else:
                cap = min(1-d-2*gamma-2*sigma,1-a-2*lm)
                gap = cap*(cap-loss)-budget
                require(cap>loss and gap>0,g,low,float(u),j,float(gap))
                worst = min(worst,gap)
    return count,used,worst

def verify():
    require(BOUNDARIES[0]==0 and 13*BOUNDARIES[-1]>=765 and len(TABLE)*w>=1)
    count = used = 0
    worst = F(1)
    for g,row in enumerate(TABLE):
        require(len(row.split())+1==len(BOUNDARIES))
        for a,b,p in zip(BOUNDARIES,BOUNDARIES[1:],row.split()):
            require(a<b)
            c,u,f = trial(g,a,b,p)
            count+=c
            used+=u
            worst=min(worst,f)
        print('Completed promotions',g,'cumulative',count,used,'minimum margin exceeds',int(10**8*worst)/10**8,flush=True)

if __name__=="__main__":
    verify()

