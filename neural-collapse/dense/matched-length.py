"""Matched full-batch ReLU experiment. Python and NumPy, float64."""
import numpy as np
rng=np.random.default_rng(858000)
A=rng.normal(size=(5,48))*np.sqrt(2/5)
W=rng.normal(size=(48,3))*np.sqrt(1/48)
labels=np.repeat(np.arange(3),2)
Y=np.eye(3)[labels]
a=labels*2*np.pi/3
base=np.column_stack((np.cos(a),np.sin(a),2*Y*(-1)**np.arange(6)[:,None]))/np.sqrt(5)
for v in map(np.array,([1,2,4,3,5],[3,-2,1,6,2])):
    base=base@(np.eye(5)-2*np.outer(v,v)/(v@v))
assert np.allclose(base@base.T,1.6*np.eye(6)-.5*(Y@Y.T)-.1)
for length in (1.,.96):
    X=base.copy()
    X[-1]*=length
    H,B=A.copy(),W.copy()
    decay=1-.12*.98*np.sqrt(2/3)/6
    last=-1
    for step in range(40001):
        pre=X@H
        F=pre.clip(min=0)
        logits=F@B
        margins=(logits*Y).sum(1)-np.where(Y,-np.inf,logits).max(1)
        if (margins<=0).any(): last=step
        if step in (4,1000,10000,40000):
            print(length,step,last,*(float(x) for x in (margins[:5].min(),margins[-1])))
        if step==40000: break
        P=np.exp(logits-logits.max(1,keepdims=True))
        G=(Y-P/P.sum(1,keepdims=True))/6
        H=decay*H+.12*X.T@((G@B.T)*(pre>0))
        B=decay*B+.12*F.T@G
    assert last==3 and margins[:5].min()>.059
    assert (.059<margins[-1]<.060) if length==1 else (0<margins[-1]<1e-12)
