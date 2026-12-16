"""Extract only the pinned integers. No execution of downloaded code."""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
import tarfile
import zlib

def decode():
    path = Path("turan-tetrahedron-0557305-sources.tar.gz")
    if sha256(path.read_bytes()).hexdigest() != "1e05f4d9e1884c4c032ab975e52c294c4ff5c8e5ca1dc34c8b79b037c3652ef9":
        raise ValueError("Zenodo v1 archive SHA-256 mismatch")
    with tarfile.open(path, mode="r:gz") as tar:
        src = tar.extractfile("verify_turan_3graph.py").read()
    if sha256(src).hexdigest() != "c4e2dc052ed164534e452db3b2f7a31483b38b657ed83ee34eed92f75f51dec1":
        raise ValueError("verifier SHA-256 mismatch")
    data = src.split(b"\n# CERTIFICATE\n")[1].replace(b"# ", b"").replace(b"\n", b"")
    records = data.split(b".")
    if len(records) != 28 or records[-1]:
        raise ValueError("record framing mismatch")
    return b"".join(zlib.decompress(b64decode(rec, validate=True)) for rec in records[:-1])

if __name__ == "__main__":
    data = decode()
    print("Uncompressed (bytes, sha256)", len(data), sha256(data).hexdigest())
    Path("cert.bin").write_bytes(data)
