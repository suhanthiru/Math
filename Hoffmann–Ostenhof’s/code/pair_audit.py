"""Check the signed pair tables in Rust without necklace orbits."""
from pathlib import Path
import subprocess,gzip,sys

def run(n):
    exe=Path('tmp')/('pair_audit.exe' if sys.platform=='win32' else 'pair_audit')
    data=gzip.decompress(Path(f'certificates/paired_{n}.txt.gz').read_bytes())
    subprocess.run([exe,str(n)],input=data,check=True)

if __name__=='__main__':
    for n in (map(int,sys.argv[1:]) if sys.argv[1:] else range(15,28)):run(n)
