from sweep import *
def report(name='move300'):
    z=State(); ix=z.order[:6900]
    m=Model(z.h[ix],z.atlas,z.V,z.t,include=(1,3,5))
    x=np.load(name+'.npz')
    assert np.array_equal(x['h'],m.h)
    y=x['alpha']
    log('mass',sum(y),'mean w',np.linalg.norm(m.weights.T@y),'derivative limited by',max(abs(m.weights.T@y)))
    for j,q in m.m.items():
        a=q.a
        B=(q.A.T@y).reshape(a.n,a.n)
        use=B.sum(axis=1)>1.e-13
        M=B[use,:][:,use]
        ev,v=np.linalg.eigh(M)
        power=np.sum(np.square(v.T@a.V[use]),axis=1)
        lam=(ev*ev@power)
        curv=ev**3@power
        sharp=-ev[0]
        print('%02d'%j,len(M),'min',round(ev[0]*1.e6,6),'max',round(ev[-1],6),'negative total',round(-ev[ev<0].sum()*1e6,5),'energy',round(4*lam*1.e12,3),'curvature',round(curv/lam,7),'10000 potential',round(np.dot(power,(2.e4*ev**2)/np.maximum(.5,1+2.e4*ev))*1.e6,5),flush=True)
    log('end')
if __name__=='__main__':report(*sys.argv[1:])
