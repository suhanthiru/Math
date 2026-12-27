import unittest
import numpy as np
import experiment as e

class Checks(unittest.TestCase):
    def test_gradient(self):
        x,theta,*_ = e.setup(5)
        i = np.arange(0,e.N,4)
        y = e.LABELS[i]
        g = e.gradient(theta,x[i],y)
        def loss(t):
            z = e.forward(t,x[i])[1]
            return np.mean(np.logaddexp.reduce(z,axis=1)-z[np.arange(len(i)),y])
        rng = np.random.default_rng(37)
        for _ in range(20):
            d = rng.normal(size=g.size)
            d /= np.linalg.norm(d)
            h = 1e-6
            self.assertAlmostEqual(g@d,(loss(theta+h*d)-loss(theta-h*d))/(2*h),places=8)

    def test_score(self):
        for z in [np.array([[1.,1.],[2.,3.]]),np.array([[0.,-50.],[5.,-995.]])]:
            ce,bad = e.score(z,np.arange(2))
            self.assertAlmostEqual(ce,np.mean(np.logaddexp.reduce(z,axis=1)-z.diagonal()))
            self.assertEqual(bad,1)
        self.assertGreater(e.score(np.array([[100.,0.]]),np.array([0]))[0],0)

    def test_geometry(self):
        for k in (3,4,6):
            h = np.repeat(np.eye(k),5,axis=0)
            w = np.eye(k)-1/k
            perfect = e.geometry(h,w)
            for key in ['R','NC1','D','dual','centered_dual','rowsum']:
                self.assertAlmostEqual(perfect[key],0)
            perturbed = e.geometry(h,w+1)
            self.assertAlmostEqual(perturbed['centered_dual'],0)
            self.assertGreater(perturbed['dual'],.5)
            h += np.random.default_rng(42).normal(size=h.shape)*.2
            mu = h.reshape(k,5,k).mean(1)
            within = np.cov((h-mu.repeat(5,axis=0)).T,bias=True)
            between = np.cov(mu.T,bias=True)
            observed = e.geometry(h,w)
            self.assertAlmostEqual(observed['R'],within.trace()/between.trace())
            self.assertAlmostEqual(observed['NC1'],(within@np.linalg.pinv(between)).trace()/k)
            self.assertAlmostEqual(observed['D'],e.geometry(9*h+15,w)['D'])

    def test_updates(self):
        for arm,(family,placement,wd) in e.ARMS.items():
            p = np.array([.1,.5])
            ref = p.copy()
            hist = []
            opt = e.Optimizer(p,arm,.01)
            for g in np.random.default_rng(21).normal(size=(25,2)):
                p = opt.step(p,g)
                hist.insert(0,g+wd*ref if placement=='coupled' else g)
                a = .9**np.arange(len(hist))
                b = .999**np.arange(len(hist))
                direction = a@hist
                if family=='adam':
                    direction = (direction/a.sum())/(np.sqrt((b@np.square(hist))/b.sum())+1e-8)
                if placement=='decoupled':
                    direction += wd*ref
                ref = ref-.01*direction
                np.testing.assert_allclose(p,ref,rtol=1e-12,atol=1e-13)

    def test_replay(self):
        job = ('smoke',1,'AD',.01,200,96,.35,16,True)
        rows,c,end,trace = e.run(job)
        self.assertEqual(end['first'],0)
        self.assertEqual(e.run(job)[2],end)
        self.assertEqual(len(c),4)
        for row in c:
            t = row['t1']
            self.assertEqual(trace[t-1:t+1,1].sum(),0)
            self.assertAlmostEqual(row['target'],row['ce0']**(1-row['frac'])*row['ce1']**row['frac'])
        self.assertAlmostEqual(e.log_fraction(1,.01,.1),.5)
        self.assertIsNone(e.log_fraction(.01,1,.1))

if __name__=='__main__':
    unittest.main()
