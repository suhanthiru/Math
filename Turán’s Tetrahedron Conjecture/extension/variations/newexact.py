"""Exact replay for a moved Gram certificate. Compilers only needed to build checkers."""
import json,struct,subprocess,sys,zlib
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from exact import T,F,D,digest,src,submit,maximum
if not __debug__:raise RuntimeError('Run with assertions enabled')
ext='.exe' if sys.platform=='win32' else ''
def extra(file):
    data=json.loads(file.read_bytes())
    assert data['shift']==[0,0,0]
    assert not data.get('cubic4')
    packet=file.with_suffix('.z')
    assert digest(packet)==data['factors_sha256']
    print('Factor deltas',digest(packet))
    adjustments=zlib.decompress(packet.read_bytes())
    width=data.get('width',4)
    assert width in (4,8)
    rows=subprocess.Popen([here/('rows'+ext),src/'cert.bin',src/'hosts.txt',here/'rows.bin',str(width)],stdin=subprocess.PIPE,cwd=here)
    rows.stdin.write(adjustments);rows.stdin.close()
    return rows
def verify(file):
    p=extra(file)
    try:
        sh=submit(file)
    finally:
        assert p.wait()==0
    assert sh==[F**2]*3
    print("Row table",digest(here/'rows.bin'))
    with (here/'rows.bin').open('rb') as g:
        def read(i,h):
            row=g.read(56)
            assert len(row)==56 and int.from_bytes(row[:8],'little')==h
            return (F**2//10**6)*sum(int.from_bytes(row[j:j+16],'little',signed=True) for j in (8,24,40))
        value=maximum(sh,read)
        assert not g.read(1)
    return value
if __name__=='__main__':verify(Path(sys.argv[1]))
