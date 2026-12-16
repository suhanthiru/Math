from prox import *
from export import emit
import zlib
def prepare(file):
    data=json.loads(Path(file+'.json').read_text())
    tab=np.fromfile(DIR/'rows.bin',dtype='<i8').reshape(-1,7)
    h,_,den,sh=moments(file)
    raw=np.fromfile(ROOT/'correia'/'moments.bin',dtype='<i8').reshape(-1,7)
    mixed=np.fromfile(DIR/'mixed.bin',dtype='<i8').reshape(-1,9)
    assert (tab[:,0]==h).all()
    def I(r,c):
        return r[:,c].astype('u8').astype(float)+r[:,c+1].astype(float)*2.**64
    gram=(I(tab,1)+I(tab,3)+I(tab,5))/(63.e24)
    num=np.bitwise_count(h).astype(float)/35+gram+raw[:,1]/(105*1e11)-(I(raw,3)+2*(I(mixed,1)+I(mixed,5)))/(5040e18)
    if file=='trial':
        ref=15133069323243256513816/27154198763918270633125
    else:
        from fractions import Fraction
        import re
        report=Path(file+'-exact.log').read_text(encoding='utf8')
        ref=float(Fraction(re.search(r'^Exact maximum (\d+/\d+)',report,re.M).group(1)))
        x=np.load(file+'.npz')
        assert np.allclose(den,x['d'],rtol=0,atol=2.e-8)
        assert np.max(abs(num/den-(x['r']+x['t'])))<1.e-7
    assert abs(max(num/den)-ref)<2.e-13
    log('Verified numeric start',h[np.argmax(num/den)],max(num/den))
    np.savez(file+'-base.npz',n=num,d=den,h=h)
def read(name,atlas):
    info=json.loads(Path(name+'.json').read_text())
    vec=np.frombuffer(zlib.decompress(Path(name+'.z').read_bytes()),'<i'+str(info.get('width',4)))
    V=[]
    off=0
    for a in atlas.blocks:
        x=vec[off:off+a.n*a.d].reshape(a.n,a.d)
        V.append(a.V+x/5.e10)
        off+=x.size
    assert off==len(vec)
    w=np.array([info['delta'][str(int(i))]/1.e11 for i in values])
    return V,w,info
class State:
    def __init__(self,file='trial'):
        path=DIR/(file+'-base.npz')
        scores=np.load(path)
        self.h,self.n,self.d=(scores[s] for s in ('h','n','d'))
        self.t=max(self.n/self.d)
        self.order=np.argsort(-self.n/self.d)
        self.atlas=Atlas()
        self.V,self.w,self.info=read(file,self.atlas)
    def save(self,name,m,move,out=None):
        v,w=move
        newV=[a+v.get(j,0.) for j,a in enumerate(self.V)]
        emit(name,newV,self.w+w,out or self.info)
def some(name,k):
    state=State()
    ix=state.order[:k]
    m=Model(state.h[ix],state.atlas,state.V,state.t,include=(3,),factors=(0.,1.,0.,0.))
    K=m.kernel()
    np.save(name+'.npy',K)
    log('K3 saved')
if __name__=='__main__':
    if sys.argv[1]=='prepare':prepare(sys.argv[2] if len(sys.argv)>2 else 'trial')
    else:some('K3',int(sys.argv[1]))
