"""Models used to test the sign, basis convention, and the crossed bound."""
from cqc import *
def published33():
    v=unit([1,-1,0]);u=ket(3,2)
    return sum(np.kron(proj(a),proj(b)) for a,b in [(v,v),(v,u),(u,v)])/3

def published24():
    return two(.5,ket(2),unit([1,1]),unit([1.,0.,1.,0.]),unit([0.,1.,0.,-1.]))

def onplane(a=.2,t=.2):
    # Coordinate |0> and the uniform Fourier ray span the plane.
    U=np.stack([ket(3),unit([0.,1.,1.])],axis=1)
    D=Z
    F=(2*np.sqrt(2)*X-Z)/3
    J=np.kron(I2,U)
    mat=(np.kron(I2+a*(X+Z),I2)+t*(np.kron(Z,D)+np.kron(X,F)))/4
    return J@mat@J.conj().T

def commuting():
    U=np.stack([ket(3),unit([0.,1.,1.])],axis=1)
    J=np.kron(I2,U)
    F=(2*np.sqrt(2)*X-Z)/3
    mat=(np.kron(I2+(Z+X)/8,I2)+np.kron(Z,Z)/2+3*np.kron(X,F)/8-np.kron(Y,Y)/2)/4
    tau=bloch(-.25,0.,-.375)
    return (J@mat@J.conj().T+np.kron(tau,proj(unit([0.,1.,-1.]))))/2

def crossed(r):
    n=r.shape[0]//2
    def chi_a(U):
        w=np.kron(I2,U)
        return S(reduce(r)[0])-sum(np.trace(m).real*S(m/np.trace(m).real)
          for j in range(n) for m in [(w.conj().T@r@w)[j::n,j::n]] if np.trace(m).real>0)
    def chi_b(U):
        w=np.kron(U,np.eye(n))
        return S(reduce(r)[1])-sum(np.trace(m).real*S(m/np.trace(m).real)
          for j in [0,n] for m in [(w.conj().T@r@w)[j:j+n,j:j+n]] if np.trace(m).real>0)
    xQ,zR=[MI(m) for m in tables(r,bases=[(fourier(2),np.eye(n)),(I2,fourier(n))])]
    h=info(r)
    total=h['q']+h['r']
    return dict(crossed1=chi_a(np.eye(n))+chi_b(fourier(2))-xQ-total,
                crossed2=chi_a(fourier(n))+chi_b(I2)-zR-total,
                lossZ=chi_b(I2)-h['q'],lossX=chi_b(fourier(2))-h['r'],**h)
if __name__=='__main__':
    print('ZQ (38)',info(published33(),3))
    print('ZQ cosets',info(published24()))
    print('crossed',crossed(onplane()))
    print('commuting',crossed(commuting()))
    print('radius example',crossed(onplane(.5,1/1000)))
