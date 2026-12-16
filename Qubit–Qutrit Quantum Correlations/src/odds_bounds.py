"""Coefficient reduction for unbounded local fields on the symmetric plane."""
import numpy as np
def coeff(U,b,r,s,cr=1/6):
    d=b/np.sqrt(2);l=np.sqrt(.5-d*d)
    C=np.cosh(U*l);H=np.sinh(U*l)/(U*l)
    t=4*U/np.expm1(2*U)
    p=np.exp(d*U);q=1/p
    def f(e,c,h,y,k):
        return (l*l*((c-(1-e*d)*U*h)*(y-(1-e*d)*U*k)-
                t*((h*y+c*k)/2+e*d*U*h*k)))*np.exp(2*e*d*U)
    def g(c,h,y,k):
        return 2*((1-d)*c-l*l*U*h)*((1+d)*y-l*l*U*k)-t*l*l*(h*y+c*k)
    def w(e):return (.5+b*b-2*e*d)*np.exp(2*e*d*U)
    A=f(1,1,r,1,r)
    B=f(-1,1,s,1,s)
    D=g(1,r,1,s)-2*cr
    E=2*f(1,1,r,C,H)+g(1,r,C,H)-2*cr*C
    F=2*f(-1,1,s,C,H)+g(C,H,1,s)-2*cr*C
    Z=f(1,C,H,C,H)+f(-1,C,H,C,H)+g(C,H,C,H)+w(1)+w(-1)-2*d*t*np.sinh(2*d*U)/U
    return A,B,D,E,F,Z
if __name__=='__main__':
    U=np.linspace(.001,10.,20000)
    for b in [np.sqrt(1/3),np.sqrt(2/3)]:
        z=U*b
        l=np.sqrt((1-b*b)/2)
        h=((l*U)/np.tanh(l*U)-1)/(l*U)**2
        a=np.array([coeff(U,b,x*h,y*h) for x in np.linspace(0,1,8) for y in np.linspace(0,1,8)]).min(0)
        print('b',b,'first negative',[(U[np.argmax(v<0)],v.min()) for v in a])
        for u in [.001,.2,.5,1.,1.5,2.,2.5,3.,4.]:
            print(u,a[:,np.argmin(abs(U-u))])
