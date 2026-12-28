"""Independent finite-section stress test for continuum 46-47.

The test uses the near-horizon limiting radial factors with the exterior
s-wave Jost amplitudes, keeps their interference phase, and varies its shift.
Translated order-four B-splines are compactly supported. No remote data.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key]="1"
import argparse
import math
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigvalsh,toeplitz,cholesky
from scipy.special import wrightomega,xlogy


def s_wave(k):
    x0=-32.
    initial=np.exp(-1j*k*x0)
    def ode(x,z):
        m=wrightomega(x-1.)
        q=m/(m+1.)**4
        return np.concatenate((z[len(k):],(q-k*k)*z[:len(k)]))
    sol=solve_ivp(ode,(x0,240.),np.r_[initial,-1j*k*initial],method="DOP853",
                  atol=1.e-12,rtol=1.e-10,t_eval=(240.,))
    assert sol.success
    f,fp=np.split(sol.y[:,-1],2)
    a=(f+1j*fp/k)/2
    b=(f-1j*fp/k)/2
    gamma=np.clip(1/abs(a)**2,0,1)
    rho=-np.conj(b)/a
    err=np.max(abs(gamma+abs(rho)**2-1))
    assert err<1.e-6 and np.max(abs(1+rho[:3]))<.025
    rho=rho/np.maximum(abs(rho),1.e-100)*np.sqrt(1-gamma)
    return gamma,rho,err


def boson(n):
    return xlogy(n+1,n+1)-xlogy(n,n)


def setup(N,d):
    # Midpoint spatial frequencies, signed pairs. Use periodic alias folding
    # for the full spline Gram matrix. Above the band only vacuum weights
    # contribute appreciably.
    dk=2*math.pi/(N*d)
    k=(np.arange(int(3.5/dk))+.5)*dk
    gamma,rho,err=s_wave(k)
    n=1/np.expm1(4*math.pi*k)
    expected=dk/math.pi*sum(boson(n)-boson(n*(1-gamma)))
    grid=dk*(np.arange(N)+.5)
    vac=np.zeros(N)
    comm=np.zeros(N)
    for shift in range(-14,14):
        f=grid+shift*2*math.pi/d
        amp=np.sinc(f*d/(2*math.pi))**8
        vac+=abs(f)*amp/2
        comm+=f*amp
    # Left and right response rows in (smear derivative, momentum) variables
    # are i*k*(1,-1), i*k*(1,1) in the near-horizon limit.
    w=k*np.sinc(k*d/(2*math.pi))**8
    hot=w*n
    cold=w*gamma*n/2
    inter=w*rho/(2*np.sinh(2*math.pi*k))
    def fold(col):
        low=np.zeros(N,dtype=complex)
        ii=np.arange(len(col))%N
        np.add.at(low,ii,col)
        np.add.at(low,-1-ii,np.conjugate(col))
        return low
    def fourier(col):
        return np.fft.ifft(col)*np.exp(1j*math.pi*np.arange(N)/N)/d
    base=fourier(vac+fold(hot)).real
    J=fourier(fold(cold)).real
    O=fourier(-1j*comm).real
    return k,base,J,O,inter,fold,fourier,expected,err


def entropy_part(V,Omega):
    chol=cholesky(V,lower=True)
    terms=np.log(np.diag(chol)).sum()
    z=eigvalsh(1j*Omega,V,check_finite=False)
    # Eigenvalues of i Omega relative to covariance are +/-1/nu.
    assert np.max(abs(z+z[::-1]))<2.e-8
    assert np.max(abs(z))<2+1.e-8
    y=np.clip(z[len(z)//2:]/2.,0.,1.)
    # Integral of log(1-t^2/nu^2), 0<t<1/2, also valid at pure endpoint.
    corr=np.zeros_like(y)
    ix=y>1.e-6
    v=y[ix]
    corr[ix]=(xlogy(1+v,1+v)-xlogy(1-v,1-v))/(2*v)-1
    return terms+sum(corr)


def finite(ncell,d,params,kind):
    k,base,J,O,inter,fold,fourier,expected,err=params
    L=(ncell+3)*d
    # Width 4*d for each compact B-spline, steps d.
    if kind=="full":
        r=inter*np.exp(1j*k*L)
    elif kind=="zero_shift":
        r=inter
    elif kind=="off":
        r=inter*0
    else:
        raise ValueError(kind)
    def sym(col):
        return toeplitz(col[:ncell])
    def antisym(col):
        assert abs(col[0])<1.e-10
        c=col[:ncell].copy()
        c[0]=0.
        return toeplitz(c,-c)
    a=sym(base)
    j=sym(J)
    o=antisym(O)
    b=sym(fourier(fold(r.real)).real)
    c=antisym(fourier(fold(-1j*r.imag)).real)
    zero=o*0
    H=np.block([[a+b,c],[-c,a-b]])
    U=H-np.block([[j,-j],[-j,j]])
    Omega=np.block([[zero,o],[o,zero]])
    val=entropy_part(H,Omega)-entropy_part(U,Omega)
    assert val>0
    return 2*val/L


def run():
    d=1.
    vals=setup(8192,d)
    p=vals[-2]
    print(f"47  s-wave reference p_S={p:.10f}, max scattering mismatch={vals[-1]:.3g}")
    print("    cells     full phase     no cross     zero shift     full rate error")
    rows=[]
    for n in (24,48,96,192,384):
        f,o,z=[finite(n,d,vals,kind) for kind in ("full","off","zero_shift")]
        print(f"    {n:4d}    {f:.10f}  {o:.10f}  {z:.10f}     {f-p:+.5g}")
        rows.append([f,o,z])
    rows=np.array(rows)
    assert abs(p-.00737896)<1.e-6
    assert np.all(np.diff(abs(rows[:,0]-p))<0)
    assert abs(rows[-1,0]-p)<1.5e-4
    assert abs(rows[-1,0]-rows[-1,1])<.0001
    assert abs(rows[-1,2]-p)>.0005
    coarse=setup(4096,d)
    cmp=finite(96,d,coarse,"full")
    print(f"    midpoint-grid change at 96 cells {abs(cmp-rows[2,0]):.3g}")
    assert abs(cmp-rows[2,0])<1.e-6


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="run tests (default)")
    parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
