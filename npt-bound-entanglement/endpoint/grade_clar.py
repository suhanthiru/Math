"""Direct small primal test for existence of a positive dual."""
from grade_newton import *
import clarabel as cl
import scipy.sparse as sp
class CTest:
    def __init__(self,d,m):
        self.data=d
        D,G,U,H,A=d
        sc,R,s,V,p=m
        self.G=[cl.PSDTriangleConeT(int(b)) for i,k,b in G]
        self.R=R;self.p=p;self.sc=sc;self.Tr=V/s[:,None]
        self.A=sp.csc_matrix(-R)
        self.P=sp.csc_matrix((len(s),len(s)))
        self.I=p.id
    def solve(self,t,verbose=False):
        c=self.Tr@(t@self.data[0].R)
        h=la.norm(c)
        s=cl.DefaultSettings()
        s.verbose=verbose
        s.max_threads=1
        s.max_iter=70
        s.tol_gap_abs=s.tol_gap_rel=s.tol_feas=1.e-9
        s.chordal_decomposition_enable=False
        f=cl.DefaultSolver(self.P,c/h,self.A,self.I,self.G,s)
        y=f.solve()
        if 'Infeasible' in str(y.status):
            print("infeasible",y.status,y.iterations,y.solve_time,flush=True);return None
        zz=np.array(y.z);gap=c/h-self.R.T@zz
        z=zz+self.R@gap
        print("status",y.status,y.iterations,'time',y.solve_time,'obj',y.obj_val,'res',la.norm(gap),'min',self.p(z,True),'norm',la.norm(z),flush=True)
        # The optimizer tends to have singular blocks. Move one tenth of a
        # percent toward a constant identity via a shifted right-hand side instead.
        return z*self.sc*h
    def margin(self,t,shift=.0001,verbose=False):
        c=self.Tr@(t@self.data[0].R)
        h=la.norm(c)
        v=c/h-shift*(self.R.T@self.I)
        s=cl.DefaultSettings();s.verbose=verbose;s.max_threads=1;s.max_iter=60
        s.tol_gap_abs=s.tol_gap_rel=s.tol_feas=1.e-8
        s.chordal_decomposition_enable=False
        f=cl.DefaultSolver(self.P,v,self.A,self.I,self.G,s)
        y=f.solve()
        if 'Infeasible' in str(y.status):
            print("infeasible",y.status,y.iterations,y.solve_time,flush=True);return None
        zz=np.array(y.z)+shift*self.I;gap=c/h-self.R.T@zz
        z=zz+self.R@gap
        print("status",y.status,y.iterations,'time',y.solve_time,'obj',y.obj_val,'res',la.norm(gap),'min',self.p(z,True),'norm',la.norm(z),flush=True)
        if self.p(z,True)<0:return None
        return z*self.sc*h
def search(n,pairs,shift=1.e-5):
    D,G,U,H,A=data=prep(n,True);m=numerical(data)
    N=CTest(data,m)
    for u,v in pairs:
        print('parameter',u,v,flush=True)
        t=target(D,u,v)
        z=N.margin(t,shift)
        if z is None:continue
        den,w=exact(A,t@D.R,z)
        obj={'k':n,'frames':[[int(i),K.tolist()] for (i,_,b),K in zip(G,U)],'weights':[[u,v,den,w]]}
        Path(f'work/cc{n}-{u}-{v}.json.gz').write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':
    search(4,[(7,18),(2,5),(41,100),(5,12),(3,7)])
