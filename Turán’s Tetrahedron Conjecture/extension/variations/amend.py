"""Change the rational Hessian list, then re-solve the ordinary Gram equalization.
All decision making here is heuristic, followed separately by exact integer checking.
"""
from fitcuts import *
def fit(name,reg,step,cap):
    L=np.load(name+'-fit.npz')
    B=json.loads(Path(name+'-fit.json').read_text())
    w=L['w']
    T=L['T'];p=L['p']
    a=nnfit(T,w,p,reg,step,cap)
    fresh={label:[] for label in families.values()}
    raw=[]
    for (k,j,z,c,n2),y in zip(B,w+a):
        label=int(sixdata()[2][j]) if k==6 else j
        q=round(1.e12*y/n2)
        if q>0:fresh[families[k]].append([label,z,q])
        raw.append(n2*q/1.e12)
    v=np.array(raw)-w
    log('predicted improvement',p@v,'adjust',np.sqrt(v@T@v),'mass',sum(raw),'trace by family',[(k,sum(t for t,z in zip(raw,B) if z[0]==k)) for k in (2,4,6)])
    return fresh
def tables(old,new):
    for k,name in families.items():
        if old[name]==new[name]:continue
        op=HF6() if k==6 else Mixed(k)
        calc=np.zeros((op.nt,op.d,op.d))
        code={u:j for j,u in enumerate(op.labels)}
        for scale,group in ((-1.,old[name]),(1.,new[name])):
            for g,z,q in group:
                vec=np.array(z,float)
                calc[code[g]]+=(q*(scale*1.e-18))*np.outer(vec,vec)
        yield k,op,calc
def correct(h,old,new):
    num=np.zeros(len(h));den=np.zeros(len(h))
    for k,op,Q in tables(old,new):
        log('adjusting',k,len(h))
        a=op.table(Q,0.0)
        b=a-op.table(Q,1.0)
        if k==6:
            def plus(tab,p):
                mat=tab.reshape(-1,16)
                q=mat[p>>15]
                return (q[:,:,0]+np.einsum('ijk,ijk->ij',op.base[p&32767],q[:,:,1:])).sum(axis=1)/7
        else:plus=lambda t,p:rows(p,t)
        step={2:6000,4:30000,6:40000}[k]
        for i in range(0,len(h),step):
            j=min(len(h),i+step)
            x=features(h[i:j],k)
            num[i:j]+=plus(a,x)
            den[i:j]+=plus(b,x)
        log('new range',min(num),max(num),min(den),max(den))
    return num,den
def alter(C,fresh):
    z=C.state
    a,b=correct(z.h,z.info,fresh)
    z.info=dict(z.info,**fresh)
    z.n=z.n+a
    z.d=z.d+b
    assert min(z.d)>.15
    C.b=z.n[C.ix]-C.t*z.d[C.ix]
    C.d=z.d[C.ix]
    log('new uncorrected peak',max(z.n/z.d),'min d',min(z.d))
def runfit(base,prefix,ref,name,stem,reg,step,cap,eta,gramsteps):
    C,y,init=start(ref,base,prefix)
    m=C.m;z=C.state
    u=fit(name,reg,step,cap)
    alter(C,u)
    G=m.move(y)
    for s in gramsteps:
        V=[a+init[0][i] for i,a in enumerate(z.V)]
        try:delta=precondition(m,V,y,abs(s),C.weights,wd=C.weights[-1])
        except linalg.LinAlgError as e:log(str(e));continue
        point=add(init,delta)
        target=add(point,G,eta)
        log('step',s,'beta',beta_norm(delta),'delta degree',np.linalg.norm(delta[1]),'end',beta_norm(point))
        for rep in range(9):
            d=change_den(C,point)
            res=reproject(C,target,eta,d,limit=15)
            if res is None or max(res[2])>=0:break
            bad=diagnose(C,stem+str(s),res)
            if not len(bad) or len(bad)>400:break
            C.extend(bad,res[1])
if __name__=='__main__':
    args=sys.argv[1:]
    runfit(*args[:5],*map(float,args[5:9]),list(map(int,args[9:])))
