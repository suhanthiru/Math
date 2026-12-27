"""Replay Tomar's qutrit three-copy certificate with a portable thread pool."""
from hashlib import sha256
from pathlib import Path
from multiprocessing.pool import ThreadPool
from types import SimpleNamespace
import sys

BASE = Path(__file__).resolve().parent / "release_ep3"
DATA = "certs/ep3_perd_d3.pkl.xz"
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for part, expected in {
        DATA: "8409f87ef6670971efdec513dc28341e32e5b4f72536eca6e7b4222636ccfc5c",
        "ep3core.py": "0f0d84a9ce257edbf9b0b6cbbff2690041fbd6aad18d139c8845e8edf547d450",
        "verify_perd.py": "98311b321bad13d2c2ea7d4b5469cc7c3ca519b96da17f78d74118297e7e1d62",
    }.items():
        assert sha256((BASE / part).read_bytes()).hexdigest() == expected
    sys.path.insert(0, str(BASE))
    import verify_perd
    verify_perd.mp = SimpleNamespace(get_context=lambda _: SimpleNamespace(Pool=ThreadPool))
    sys.exit(0 if verify_perd.verify_file(str(BASE / DATA), 2) else 1)
