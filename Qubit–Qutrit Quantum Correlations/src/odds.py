"""Sufficient scalar bounds for the Gibbs plane odds inequality. Experimental."""
import numpy as np
from scipy.optimize import minimize
def test(U,x,y,b,lo=True,returnterms=False):
    a=1/np.sqrt(2);d=a*b;l=np.sqrt(.5-d*d)
    F=np.hypot(l*U,x);G=np.hypot(l*U,y)
    S=l*U*np.sinh(F)/F;T=l*U*np.sinh(G)/G
    C=np.cosh(F);D=np.cosh(G)
    p=np.exp(d*U);q=1/p
    E=(l*C-(1-d)*S)**2+(a-b)**2
    M=(l*D-(1+d)*T)**2+(a+b)**2
    if lo:A=(np.sqrt(E)*p+np.sqrt(M)*q)**2
    else:
        X=x*np.sinh(F)/F;Y=y*np.sinh(G)/G
        A=E*p*p+M*q*q+2*(((1-d)*C-l*S)*((1+d)*D-l*T)-abs(a*a-b*b)*X*Y)
    B=(d*(p*p*(1+S*S)-q*q*(1+T*T))+l*(p*C+q*D)*(p*S+q*T))*4/np.expm1(2*U)
    if returnterms:return A,B
    return B/A
def run():
    rng=np.random.default_rng(3667)
    N=170000
    for b in [np.sqrt(1/3),np.sqrt(2/3),.5]:
        for lo in [True,False]:
            U=10**rng.uniform(-2,1.25,size=N)
            x,y=abs(rng.normal(size=(2,N)))*(1+U)
            R=test(U,x,y,b,lo)
            print(b,lo,R.max(),sum(R>1),flush=True)
            if max(R)>1:
                i=np.argmax(R);z=R>1
                print('range',U[z].min(),U[z].max(),U[i],x[i],y[i],flush=True)
                sol=minimize(lambda w:-test(*w,b,lo),[U[i],x[i],y[i]],method='L-BFGS-B',bounds=[(.0001,20.)]*3)
                print(sol.x,-sol.fun,flush=True)
if __name__=='__main__':run()
