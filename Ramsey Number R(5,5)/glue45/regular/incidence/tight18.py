from leanlp import *
def table(m=18):
    lp=setup(2,18,20)
    w={('faces',(3,3)):6,('edge',1):-2,('edge',2):-7,('faces',(2,4)):2,('faces',(2,2)):28,('faces',(2,3)):22}
    weights=np.array([w.get(i,0) for i in lp.a])
    feasible=[]
    for j,(i,v) in enumerate(zip(lp.v,weights@lp.A)):
        cost=int(v)+(16*(i[1]-18) if i[0]=='c' else 0)
        assert cost<=0
        if i[0]=='c' or not cost:
            print(i,cost,'eq',[(r,int(y)) for r,y in zip(lp.a,lp.A[:,j].todense().A1) if y])
        if not cost:feasible.append(j)
    print("try tighter equality supports",flush=True)
    for j in feasible:
        c=np.zeros(len(lp.v));c[j]=-1
        q=linprog(c,A_eq=lp.A,b_eq=lp.b,bounds=(0,None),method='highs',options={'threads':1})
        if q.success and q.fun<-1e-7:print('positive',lp.v[j],-q.fun)
if __name__=='__main__':table()
