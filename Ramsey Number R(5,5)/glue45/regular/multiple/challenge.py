"""Negative controls on both catalogues and the proof stream."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys
exe = str(Path(sys.argv[1]).resolve())
rows = Path('triple.rows').read_text().splitlines()
piece = Path('triple.0.proof').read_bytes()

def challenge(name, lines, data, expect):
    with TemporaryDirectory(dir='.') as tmp:
        Path(tmp, 'triple.rows').write_text('\n'.join(lines)+'\n')
        Path(tmp, 'triple.0.proof').write_bytes(data)
        result = subprocess.run([exe], cwd=tmp, capture_output=True,
               env=dict(os.environ, THREADS='1'), text=True)
        if result.returncode == 0 or 'VERIFIED' in result.stdout or expect not in result.stderr:
            raise RuntimeError((name,result.returncode,result.stderr[:350]))
        print(name, 'rejected', expect, flush=True)

challenge('missing first C',rows[:1]+rows[2:],piece,'missing terminal graph')
challenge('missing last D',rows[:-1],piece,'missing terminal graph')
challenge('zero vector',rows,bytes([2])+bytes(3)+piece[1:],'invalid inequality')
challenge('truncated proof',rows,piece[:-1],'index out of bounds')
