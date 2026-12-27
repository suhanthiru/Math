"""Compare SGDW against its exact coupled heavy-ball representation."""
import experiment as e
from summarize import read
from concurrent.futures import ProcessPoolExecutor
import numpy as np

def check(row):
    seed,lr = int(row['seed']),row['lr']
    x,theta,stream,_ = e.setup(seed)
    decoupled = e.Optimizer(theta,'SD10',lr)
    mu,wd = decoupled.b1,decoupled.wd
    q = 1-lr*wd
    coupled = e.Optimizer(theta,'SC',lr,b1=mu*q)
    coupled.wd = (1-mu)*wd
    coupled.m[:] = (decoupled.m+wd*theta)/q
    other = theta.copy()
    order = e.batches(stream,16)
    max_param,max_grad,max_state = 0.,0.,0.
    for _ in range(4000):
        idx = next(order)
        g = e.gradient(theta,x[idx],e.LABELS[idx])
        h = e.gradient(other,x[idx],e.LABELS[idx])
        theta = decoupled.step(theta,g)
        other = coupled.step(other,h)
        max_param = max(max_param,abs(theta-other).max())
        max_grad = max(max_grad,abs(g-h).max())
        max_state = max(max_state,abs((decoupled.m+wd*theta)/q-coupled.m).max())
    assert e.digest(theta)==row['final']
    metrics = e.geometry(e.forward(other,x)[0],e.unpack(other)[1])
    return dict(seed=seed,lr=lr,mu=mu,wd=wd,mu_coupled=coupled.b1,wd_coupled=coupled.wd,
                max_parameter_error=max_param,max_gradient_error=max_grad,max_buffer_error=max_state,
                final_R_error=abs(metrics['R']-row['R']),final_D_error=abs(metrics['D']-row['D']))

def main():
    jobs = [row for row in read('base','runs') if row['arm']=='SD10']
    with ProcessPoolExecutor(max_workers=3) as pool:
        rows = list(pool.map(check,jobs))
    e.save_csv(e.ROOT/'tables'/'momentum.csv',rows)
    for lr in (.003,.01,.03):
        subset = [row for row in rows if row['lr']==lr]
        print(lr,len(subset),{k:max(r[k] for r in subset) for k in rows[0] if k.endswith('error')})
if __name__=='__main__':
    main()
