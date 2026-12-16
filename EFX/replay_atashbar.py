"""Replay Tohid Atashbar's published (4,3,3) tree. Source and license in README."""
import gzip, hashlib, json, subprocess, sys, tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Upstream checks require assertions")
base = Path('atashbar')
source = base / 'cert_n4_4_3_3.json.gz'
raw = gzip.decompress(source.read_bytes())
digest = hashlib.sha256(raw).hexdigest()
if digest != "3588a990196b9aba4cd3dd08c0990a7b18ac4eb0cf6a930203e59c66ff9b09f2":
    raise ValueError("Certificate digest mismatch")
print("Uncompressed SHA-256", digest, flush=True)
with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
    obj = json.loads(raw)
    if (obj["n"], obj["m"]) != (4, [4,3,3]):
        raise ValueError("Header mismatch")
    path = Path(tmp) / 'replay.json'
    path.write_bytes(raw)
    for checker, args in [('verify_cert.py', []), ('verify2.py', ['1500'])]:
        subprocess.run([sys.executable, str(base / checker), str(path), *args], check=True)
