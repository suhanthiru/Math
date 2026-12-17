"""Independent check of saved numerical channels via Kraus matrices and NumPy.

This replays signed comparisons on the archived examples. It does not
check the full screening counts or serve as an interval certificate.
"""
from pathlib import Path
import numpy as np
import json

def mat(y):
    x=list(y)+[0]*3
    M=np.diag(x[:3]).astype(complex)
    for k,(i,j)in enumerate([(1,2),(2,0),(0,1)]):
        M[i,j]=x[3+k]+1j*x[6+k]
        M[j,i]=M[i,j].conjugate()
    return M

def neg(s):
    p=np.array(s).real
    assert min(p)>-1.e-12
    p=p[p>0.]
    return p@np.log(p)

def build(y):
    a,t,c,d,h,b,g,phi=(list(y)+[0]*3)[:8]
    q=np.ones(3)/np.sqrt(3)
    e=np.array([2.,-1.,-1.])/np.sqrt(6)
    w=np.array([0.,1.,-1.])/np.sqrt(2)
    v=e*np.cos(a)+np.exp(1j*b)*w*np.sin(a)
    z=-e*np.sin(a)+np.exp(1j*b)*w*np.cos(a)
    u=v*np.cos(t)*np.exp(1j*g)
    R=np.array([[np.cos(c),-np.sin(c)],[np.exp(1j*phi)*np.sin(c),np.exp(1j*phi)*np.cos(c)]])
    L=np.column_stack([v*np.sin(t),z])@R
    K=np.array([q,u,np.zeros(3)]).conj()
    ops=[K]
    for j,x in enumerate([d,h]):
        for m,fac in [(1,np.sin(x)),(2,np.cos(x))]:
            D=np.zeros((3,3),complex);D[m]=L[:,j].conj()*fac;ops.append(D)
    assert np.linalg.norm(sum(k.conj().T@k for k in ops)-np.eye(3))<2.e-14
    assert np.linalg.norm(sum(np.outer(k[0].conj(),k[0])for k in ops)-np.outer(q,q))<2.e-14
    return ops

def loss(P,T,y=None):
    if y is None:
        def f(M):return neg(np.linalg.eigvalsh(M))-neg(M.diagonal())
    else:
        ops=build(y)
        r=np.array([1.,np.sqrt(2),0.])/np.sqrt(3)
        def f(M):
            D=sum(k@M@k.conj().T for k in ops)
            p=np.vdot(r,D@r)
            return neg(np.linalg.eigvalsh(D))-neg([p,D.trace()-p])
    return f(P)+f(T)-f(P+T)

def verify(w):
    p=mat(w['P']);t=mat(w['T'])
    assert abs(np.trace(p+t)-1)<1.e-14
    L=loss(p,t)
    is_complex='fixed' in w
    dif=[abs(L-w['loss' if is_complex else 'l'])]
    raw=w['fixed' if is_complex else 'vals']
    for i in range(3):
        y=[i*np.pi*2/3,0,0,0,0]
        if not is_complex and w.get('t'):y[1]=np.arcsin(np.sqrt(w['t']))
        dif.append(abs(loss(p,t,y)-raw[i]))
    if is_complex:
        for i,y in enumerate([[0,np.pi/2,0,0,0],[0,np.pi/2,0,np.pi/4,np.pi/4]]):
            dif.append(abs(loss(p,t,y)-raw[i+3]))
    if 'sol'in w:
        y=w['sol']['y']
        L2=loss(p,t,y)
        dif.append(abs(L2-L*(w['sol']['f']+1)))
        assert L2<L
    assert max(dif)<2.e-11,dif
    return max(dif)

def main():
    real=[json.loads(x)for x in Path('results/channel.jsonl').read_text().splitlines()]
    complex_=json.loads(Path('results/channel-complex.json').read_text())
    for i,r in enumerate(real+[complex_]):
        rows=r['worst']+r.get('w2',[])
        print(i,r.get('cnt',r.get('counts')),len(rows),'saved cases. max absolute error',max(map(verify,rows)))
        assert not r.get('remaining',[])
if __name__=='__main__':main()
