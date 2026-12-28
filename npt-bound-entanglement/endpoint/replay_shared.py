"""Replay the Mishra-Senthilkumar matrix-valued Hermitian endpoint verification.
Requires the pinned original files. No build or optimization pipeline is loaded.
"""
from pathlib import Path
from hashlib import sha1
from importlib.util import module_from_spec,spec_from_file_location
import json,sys,pickle,os
from types import SimpleNamespace

ROOT=Path(__file__).resolve().parent/'references'
commit='7d358036d24acc3bf7efa35075dff964cce25067'
base='https://raw.githubusercontent.com/anshM123/werner-npt-research/'+commit+'/four-replica-notes/code/'


def validate(download=False):
    items=json.loads((ROOT/'shared_refs.json').read_text(encoding='utf8'))
    assert len(items)==16
    for p,h in items.items():
        f=ROOT/p
        assert f.resolve().is_relative_to(ROOT)
        if download and not f.is_file():
            from urllib.request import urlopen
            f.parent.mkdir(exist_ok=True,parents=True)
            with urlopen(base+p,timeout=120) as s:data=s.read()
        else:data=f.read_bytes()
        assert sha1(b'blob '+str(len(data)).encode('ascii')+b'\0'+data).hexdigest()==h,p
        if not f.is_file():f.write_bytes(data)
    print('Original git blobs match',len(items),commit,flush=True)


class Reader(pickle.Unpickler):
    def find_class(self,module,name):
        allowed={
            'numpy':('dtype','ndarray'),
            'numpy.core.multiarray':('_reconstruct','scalar'),
            'numpy._core.multiarray':('_reconstruct','scalar'),
            'numpy.core.numeric':('_frombuffer',),
            'numpy._core.numeric':('_frombuffer',),
            'gmpy2.gmpy2':('from_binary',),
            'gmpy2':('from_binary',),
        }
        if name not in allowed.get(module,()):raise ValueError(module,name)
        return super().find_class(module,name)


def run():
    os.chdir(ROOT/'exact4L')
    spec=spec_from_file_location('pinned_hermitian','verifyL.py')
    v=module_from_spec(spec)
    spec.loader.exec_module(v)
    v.pickle=SimpleNamespace(load=lambda s:Reader(s).load())
    results=[]
    def log(*a,**kw):
        if len(a)==1 and a[0] in ('VERIFIED','VERIFICATION FAILED'):results.append(a[0])
        print(*a,**kw)
    v.print=log
    v.main()
    assert results==['VERIFIED']


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    download='--download' in sys.argv
    if download:sys.argv.remove('--download')
    validate(download)
    run()
