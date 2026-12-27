"""Independent numerical checks of the equations in proof.md."""
import unittest
import reduced as r
import numpy as np
from experiment import Optimizer, score, geometry

def numerical_jacobian(f,x,h=1e-5):
    return np.column_stack([(f(x+h*e)-f(x-h*e))/(2*h) for e in np.eye(len(x))])

def single_gradient(x,n):
    k = len(x)-n
    z = np.outer(x[:n],x[n:])
    p = np.exp(z-np.logaddexp.reduce(z,axis=1)[:,None])
    p[:,0] -= 1
    return np.r_[p@x[n:],p.T@x[:n]]/(n*k)

class TheoryChecks(unittest.TestCase):
    def test_threshold(self):
        for k,n in [(3,2),(4,16),(7,5)]:
            wd = .7
            bound = np.sqrt(k*(k-1)/n)/(wd*k*k)
            with self.assertRaises(ValueError):
                r.equilibrium(k,n,wd,bound*1.01)
            for eps in (bound*1e-6,bound*.01,bound*.99):
                x = r.equilibrium(k,n,wd,eps)
                g = single_gradient(x,n)
                np.testing.assert_allclose(wd*x,-g/(np.abs(g)+eps),atol=1e-13)
                self.assertLess(x[n:].sum(),0)
                self.assertGreater(x[:n].min(),0)
                if eps>.9*bound:
                    _,H = r.column_derivatives(x,n)
                    self.assertLess(np.linalg.eigvalsh(H)[0],0)
                    regularizer = np.diag(wd*(np.abs(g)+eps)**2/eps)
                    self.assertGreater(np.linalg.eigvalsh(H+regularizer)[0],0)
                    J = r.linearization(g,H,.001,wd,eps,.9,.8)
                    self.assertLess(max(abs(np.linalg.eigvals(J))),1)

    def test_full_derivative(self):
        for k,n in [(3,2),(4,16),(7,5)]:
            x = r.equilibrium(k,n,r.LAMBDA,r.EPS)
            g,H = r.column_derivatives(x,n)
            np.testing.assert_allclose(numerical_jacobian(lambda v: single_gradient(v,n),x),H,atol=1e-10)
            eta = r.critical_step(g,H,r.LAMBDA,r.EPS,r.B1,r.B2)
            for ratio in (.9,1,1.1):
                lr = eta*ratio
                # State coordinates are position and first moment deviations,
                # then (v-v*)/(2g). Use raw moments in the update.
                def step(state):
                    dx,dm,dv = np.split(state,3)
                    grad = single_gradient(x+dx,n)
                    m = r.B1*(g+dm)+(1-r.B1)*grad
                    v = r.B2*(g*g+2*g*dv)+(1-r.B2)*grad**2
                    pos = (1-r.LAMBDA*lr)*(x+dx)-lr*m/(np.sqrt(v)+r.EPS)
                    return np.r_[pos-x,m-g,(v-g*g)/(2*g)]
                scale = np.r_[np.ones_like(g),np.abs(g),np.abs(g)]
                J = numerical_jacobian(lambda y:step(y*scale)/scale,np.zeros_like(scale))
                exact = r.linearization(g,H,lr,r.LAMBDA,r.EPS,r.B1,r.B2)
                np.testing.assert_allclose(J,exact*scale[None,:]/scale[:,None],atol=1e-8,rtol=1e-7)
                roots = np.linalg.eigvals(J)
                if ratio==1:
                    self.assertLess(np.min(abs(roots+1)),1e-7)
                else:
                    self.assertEqual(max(abs(roots))<1,ratio<1)

    def test_dense_network_realization(self):
        k,n = 4,5
        rng = np.random.default_rng(401)
        x = r.stack(r.equilibrium(k,n,.6,1e-8),k,n)+rng.normal(0,.07,(k,n+k))
        y = np.repeat(np.arange(k),n)
        h,w = r.arrays(x,n)
        a = np.where(h>0,h,-rng.uniform(.02,.6,size=h.shape))
        # Dense one-hot inputs. Use independent, explicit AdamW equations here.
        inputs = np.eye(len(y))
        params = [a,w]
        first = [np.zeros_like(t) for t in params]
        second = [np.zeros_like(t) for t in params]
        opt = Optimizer(x,'AD',.01)
        opt.wd = .6
        for t in range(1,201):
            loss,margin,g = r.evaluate(x,n)
            h0,w0 = r.arrays(x,n)
            pre = inputs@a
            h = np.maximum(pre,0)
            z = h@w
            np.testing.assert_allclose(h,h0,atol=1e-11)
            np.testing.assert_allclose(w,w0,atol=1e-11)
            self.assertAlmostEqual(score(z,y)[0],loss)
            self.assertGreater(margin,0)
            p = np.exp(z)
            p /= p.sum(axis=1,keepdims=True)
            p[np.arange(len(y)),y] -= 1
            p /= len(y)
            gradients = (inputs.T@((p@w.T)*(pre>0)),h.T@p)
            for j,grad in enumerate(gradients):
                first[j] = .9*first[j]+.1*grad
                second[j] = .999*second[j]+.001*grad**2
                params[j] *= .994
                params[j] -= .01*(first[j]/(1-.9**t))/(np.sqrt(second[j]/(1-.999**t))+1e-8)
            x = opt.step(x,g)

    def test_sgd_equilibrium(self):
        k,n = 4,16
        x = r.equilibrium(k,n,.6,1e-8)
        m = x[0]*(x[n]-x[-1])
        u,wd = r.sgd_equilibrium(k,n,m)
        self.assertAlmostEqual(u[0]*(u[n]-u[-1]),m)
        g,H = r.column_derivatives(u,n)
        np.testing.assert_allclose(g + wd*u,0,atol=1e-14)
        self.assertLess(.1*(np.linalg.eigvalsh(H)[-1]+wd),3.8)
        self.assertAlmostEqual(u[n:].sum(),0)
        for point in [x,u]:
            metrics = geometry(*r.arrays(r.stack(point,k,n),n))
            for key in ('R','D','centered_dual'):
                self.assertAlmostEqual(metrics[key],0)

if __name__=='__main__':
    unittest.main()
