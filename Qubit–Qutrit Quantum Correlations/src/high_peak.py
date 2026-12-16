"""Determine a threshold on q0 for qubit-qutrit CQC, by skew
information of an arbitrary standard-basis score. The Fourier ray
is the equal superposition.
"""
from fair_sos import *
from fractions import Fraction
def test(theta=19/120,m=0.,show=True,n=2):
    # Tr beta A^2 + lambda <P> <= 2 L_A/3theta +.., A traceless diagonal.
    E=[np.diag(x) for x in np.array([[2,-1,-1],[0,1,-1]])/np.sqrt([[6],[2]])]
    b=cp.Variable()
    k=cp.Variable()
    I1=sym(mul(np.ones((3,3))/3.))
    I2=sym(mul(I))
    Z=cp.Variable((9,9))
    def entry(i,j):
        G=cost(skew(E[i]),skew(E[j]))-theta*mul(E[i]@E[j])
        if i==j:return G*b+k*I2-I1
        return G*b+Z-Z.T
    M=cp.bmat([[entry(0,0),entry(0,1)],[entry(0,1).T,entry(1,1)]])
    p=cp.Problem(cp.Minimize(k),[b>=0,M>>0])
    p.solve(solver='CLARABEL')
    if show:print('threshold',theta,m,float(k.value),'multipliers',float(b.value),float(k.value),np.linalg.eigvalsh(M.value)[:6],flush=True)
    return float(k.value),M.value,b.value,k.value
if __name__=='__main__':
    for w in (19/120,.16,1/6,.18,.215):
        test(w)
