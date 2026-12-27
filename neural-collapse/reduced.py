"""Compute the gated equilibria, check their spectra and train from perturbed weights."""
from experiment import ROOT, Optimizer, save_csv, geometry
import numpy as np

K, N = 4, 16  # N here is samples PER CLASS
LAMBDA, EPS = .6, 1e-8
B1, B2 = .9, .999

def equilibrium(k, n, wd, eps):
    r = k-1
    ceiling = np.sqrt(k*r/n)/(wd*k*k)
    if not (0 < eps < ceiling):
        raise ValueError('No positive equilibrium at these parameters')
    def values(c):
        p, b = r/(r+c)/wd, 1/(1+c)/wd
        a = 2/(1+np.sqrt(1+4*n*c/(r*wd*(p+b))))/wd
        s = np.exp(-a*(p+b))
        return c*a*s/(k*(1+r*s)), a, p, b
    low, high = 0.,1.
    while values(high)[0] < eps:
        high *= 2
    for _ in range(120):
        mid = (low+high)/2
        if values(mid)[0] < eps:
            low = mid
        else:
            high = mid
    _,a,p,b = values((low+high)/2)
    return np.r_[np.full(n,a),p,np.full(r,-b)]

def sgd_equilibrium(k,n,margin):
    scale = np.sqrt((k-1)/(k*n))
    q = 1/(np.exp(margin)+k-1)
    a = np.sqrt(margin*scale)
    delta = margin/a
    return np.r_[np.full(n,a),delta*(k-1)/k,np.full(k-1,-delta/k)], q*scale

def column_derivatives(u,n):
    """Single class block. Label 0. Keep the 1/(K n) loss normalization."""
    a,w = u[:n],u[n:]
    k = len(w)
    grad,hess = np.zeros_like(u),np.zeros((len(u),len(u)))
    for i,s in enumerate(a):
        jac = np.zeros((k,len(u)))
        jac[:,i] = w
        jac[:,n:] = s*np.eye(k)
        prob = np.exp(s*(w-w.max()))
        prob /= prob.sum()
        fisher = np.diag(prob)-np.outer(prob,prob)
        residual = prob.copy()
        residual[0] -= 1
        grad += jac.T@residual
        hess += jac.T@fisher@jac
        hess[i,n:] += residual
        hess[n:,i] += residual
    return grad/(k*n),hess/(k*n)

def linearization(g,H,eta,wd,eps,b1,b2):
    """Use delta v/(2g) as the third state, valid at nonzero gradient entries."""
    I = np.eye(len(g))
    Z = 0*I
    M = np.hstack(((1-b1)*H,b1*I,Z))
    V = np.hstack(((1-b2)*H,Z,b2*I))
    d = np.abs(g)[:,None]+eps
    X = np.hstack(((1-eta*wd)*I,Z,Z)) - eta*(M-np.abs(g[:,None])/d*V)/d
    return np.vstack((X,M,V))

def critical_step(g,H,wd,eps,b1,b2):
    d = np.abs(g)+eps
    r = np.abs(g)/d
    scale = np.sqrt(((1-b1)/(1+b1)-r*(1-b2)/(1+b2))/d)
    largest = np.linalg.eigvalsh(H*np.outer(scale,scale))[-1]
    return 2/(wd+largest)

def spectrum(k,n,wd,eps,b1,b2):
    x = equilibrium(k,n,wd,eps)
    g,H = column_derivatives(x,n)
    residual = np.max(np.abs(wd*x + g/(np.abs(g)+eps)))
    m = x[0]*(x[n]-x[-1])
    assert 2*m/(1+(k-1)*np.exp(-m)) > 1
    assert np.linalg.eigvalsh(H)[0] > -1e-12 and residual < 1e-10
    bound = critical_step(g,H,wd,eps,b1,b2)
    for ratio in (.01,.1,.5,.9,.99,1,1.01,1.1,1.5):
        J = linearization(g,H,ratio*bound,wd,eps,b1,b2)
        roots = np.linalg.eigvals(J)
        radius = np.max(abs(roots))
        minus_one = np.min(abs(roots+1))
        assert (radius < 1 if ratio<1 else radius>1 if ratio>1 else minus_one<1e-9)
        yield dict(k=k,n=n,wd=wd,eps=eps,b1=b1,b2=b2,margin=m,eta_star=bound,
                   ratio=ratio,radius=radius,dist_minus_one=minus_one,stationarity=residual)

def stack(column,k,n):
    # In local coordinates the target class always comes first.
    return np.tile(column,(k,1))

def arrays(theta,n):
    k = len(theta)
    a = theta[:,:n]
    w = np.array([np.roll(row,i) for i,row in enumerate(theta[:,n:])])
    h = (np.eye(k)[:,None,:]*a[:,:,None]).reshape(k*n,k)
    return h,w

def evaluate(theta,n):
    a,w = theta[:,:n],theta[:,n:]
    k = len(w)
    diff = a[:,:,None]*(w[:,None,:]-w[:,None,:1])
    e = np.exp(diff)
    den = e.sum(axis=2)
    r = e/den[:,:,None]
    r[:,:,0] -= 1
    grad = np.concatenate([(r*w[:,None,:]).sum(axis=2),
                           (r*a[:,:,None]).sum(axis=1)],axis=1)/(k*n)
    return np.log(den).mean(),-diff[:,:,1:].max(),grad

def trajectories(steps=120000):
    k,n = K,N
    col = equilibrium(k,n,LAMBDA,EPS)
    m = col[0]*(col[n]-col[-1])
    col_s,wd_s = sgd_equilibrium(k,n,m)
    eq_ad, eq_sc = stack(col,k,n),stack(col_s,k,n)
    for seed in range(8):
        rng = np.random.default_rng(seed+400)
        initial = eq_ad + .15*rng.normal(size=eq_ad.shape)
        for arm,wd,eq,lr in [('AD',LAMBDA,eq_ad,.01),('SC',wd_s,eq_sc,.1)]:
            theta = initial.copy()
            opt = Optimizer(theta,arm,lr)
            opt.wd = wd
            lowest = np.inf
            for t in range(steps+1):
                loss,margin,grad = evaluate(theta,n)
                lowest = min(lowest,margin)
                if not (theta[:,:n].min()>0 and margin>0):
                    raise ValueError('Left active sector or lost interpolation')
                if t in (0,1,2,5,10,20,50,100,150,200,300,500,750,1000,1500,2000,3000,
                         4000,5000,6000,8000,10000,12000,15000,20000,30000,40000,60000,80000,100000,steps):
                    h,w = arrays(theta,n)
                    yield dict(seed=400+seed,arm=arm,lr=lr,wd=wd,t=t,ce=loss,
                               min_margin=lowest,residual=np.max(abs(theta-eq)),**geometry(h,w))
                if t<steps:
                    theta = opt.step(theta,grad)
            if np.max(abs(theta-eq)) >= 1e-5:
                raise AssertionError((arm,seed,t,np.max(abs(theta-eq))))

def main():
    directory = ROOT/'logs'/'gated'
    directory.mkdir(parents=True,exist_ok=True)
    spectra = []
    for args in [(K,N,LAMBDA,EPS,B1,B2),(3,2,.72,1e-4,.1,.75),
                 (5,9,.55,1e-5,.8,.8),(8,4,.7,1e-6,0.,.99)]:
        spectra.extend(spectrum(*args))
    save_csv(directory/'spectrum.csv',spectra)
    print(spectra[5],flush=True)
    rows = list(trajectories())
    save_csv(directory/'training.csv',rows)
    for arm in ('AD','SC'):
        final = [r for r in rows if r['arm']==arm and r['t']==120000]
        print(arm,'max error vs theory',max(r['residual'] for r in final),final[0])

if __name__=='__main__':
    main()
