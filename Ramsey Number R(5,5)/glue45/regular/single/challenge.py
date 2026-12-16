"""Check that corrupting a witness or the proof stream prevents acceptance."""
from pathlib import Path
import subprocess
import sys
import tempfile

verify = str(Path(sys.argv[1]).resolve())
original = Path('single.cert').read_bytes()
if original[:8] != b'SINGLES1' or not 2 <= original[8] <= 16:
    raise ValueError('unexpected first node')
size = (13 * original[8] + 7) // 8
def reject(name, proof):
    with tempfile.TemporaryDirectory(dir='.') as temp:
        bad = Path(temp) / 'mutated.cert'
        bad.write_bytes(proof)
        trial = subprocess.run([verify, str(bad)], capture_output=True, text=True)
        if trial.returncode == 0 or 'VERIFIED visits' in trial.stdout:
            raise RuntimeError(name + ' accepted')
        print(name, 'rejected', trial.returncode,
              ' '.join(trial.stderr.strip().splitlines()[1:3])[:220], flush=True)

reject('zero-vector', original[:9] + bytes(size) + original[9 + size:])
reject('malformed width', original[:8] + b'\xff' + original[9:])
reject('last byte missing', original[:-1])
reject('trailing node', original + b'\0')
