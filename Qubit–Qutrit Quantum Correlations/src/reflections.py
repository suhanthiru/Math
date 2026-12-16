"""Compare G with the nine qutrit averages under Weyl reflections.
Negative values of max(G-G_twirl) obstruct a proposed rank reduction."""
import argparse,json
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import minimize
from cqc import *
from search import logm_pos,likelihood

def reflections():
    x=np.roll(np.eye(3),1,axis=0)
    z=np.diag(fourier(3)[:,1]*np.sqrt(3))
    g=[np.linalg.matrix_power(x,i)@np.linalg.matrix_power(z,j) for i in range(3) for j in range(3)]
    J=np.eye(3)[[0,2,1]]
    return np.array([u@J@u.conj().T for u in g])
def logscore(x):
    lam,u=np.linalg.eigh(x)
    return (u*np.log(lam.clip(min=1.e-24))[:,None,:])@u.conj().transpose(0,2,1)
S=reflections()
T=np.kron(I2,S)
U=basis(2,3)
def losses(r):
    M=np.concatenate([r[None,:,:],(r+T@r@T)/2],axis=0)
    B=np.trace(M.reshape(10,2,3,2,3),axis1=1,axis2=3)
    g=logscore(M)-np.kron(I2,logscore(B))
    for V in (np.eye(6),U):
        p=(V.conj().T@M@V).diagonal(axis1=1,axis2=2).real.reshape(10,2,3)
        x=np.log(p.clip(1.e-24))-np.log(p.sum(1,keepdims=True).clip(1.e-24))
        g-=(V*x.reshape(10,1,6))@V.conj().T
    grad=g[0]-(g[1:]+T@g[1:]@T)/2
    return np.einsum('ijk,kj->i',grad,r).real,grad
def cost(x,temp):
    u=unpack(x,6)
    r=gram(u)
    f,g=losses(r)
    p=np.exp(temp*(f-f.max()))
    val=f.max()+np.log(p.sum())/temp
    h=np.einsum('i,ijk->jk',p/p.sum(),g)
    d=h@u;n=np.vdot(u,u).real
    return val,pack((2/n)*(d-u*np.vdot(u,d).real/n))
def trial(seed):
    rng=np.random.default_rng(seed)
    k=2+seed%5
    w=unit(random_vec(rng,(6,k)))
    if seed%3==0:w=w.real+.05*w
    if seed%3==1:
        w=.05*w+(np.eye(6)+T[0])@w/2
    x=pack(w/np.linalg.norm(w))
    for t in [70,4000,1.e6]:
        v=minimize(cost,x,args=(t,),jac=True,method='L-BFGS-B',options=dict(maxiter=240,ftol=1.e-13))
        x=v.x
    r=gram(unpack(x,6));a,b=reduce(r)
    return dict(seed=seed,k=k,loss=losses(r)[0].tolist(),rho=save_matrix(r),
                alice=[np.trace(a@v).real for v in (X,Y,Z)],**info(r))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--starts',type=int,default=20);p.add_argument('--workers',type=int,default=3)
    args=p.parse_args()
    rng=np.random.default_rng(737);x,d=rng.normal(size=(2,72));h=1.e-5
    y=gram(unpack(x,6));real=info(y)['gap']-np.array([info((y+t@y@t)/2)['gap'] for t in T])
    if max(abs(real-losses(y)[0]))>1.e-12:raise ArithmeticError('mismatch')
    if abs((cost(x+h*d,20)[0]-cost(x-h*d,20)[0])/(2*h)-cost(x,20)[1]@d)>1.e-7:raise ArithmeticError('grad')
    with ProcessPoolExecutor(args.workers) as pool,open('results/reflections.jsonl','w') as f:
        for r in pool.map(trial,range(71881,71881+args.starts)):
            print(json.dumps(r),file=f,flush=True)
            print(r['seed'],max(r['loss']),r['gap'],r['alice'],flush=True)
if __name__=='__main__':main()
