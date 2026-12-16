"""Run the original ref4 checker with the expanded PP and PU boxes.
Archive source by U. Nyam-Osor, Zenodo 24194413, checker2/ref4_verify_m.py.
Only data path, intervals, slice list and final exit status change.
"""
import hashlib, subprocess, tempfile, zipfile, sys
from pathlib import Path
root=Path(__file__).resolve().parent
archive=root/'paired'/'paircap_supplement.zip'
if hashlib.sha256(archive.read_bytes()).hexdigest()!='25d55f9047661cb08018a96a76999ddcc83a1db5d34e999ee20c4a99c1a12222':
    raise ValueError("incorrect archive")
with zipfile.ZipFile(archive) as z:
    src=z.read("checker2/ref4_verify_m.py").decode()
    cert=z.read("certificate/k6d12_a.json")
def patch(a,b):
    global src
    if src.count(a)!=1: raise ValueError(a)
    src=src.replace(a,b)
patch('Hb = (-h, h);', 'Hb = (Fr(-40001,80000), Fr(40001,80000)); Ub = (Fr(-80001,160000), Fr(80001,160000));')
patch("[Ob if nm == 'UU' else Hb]", "[{'UU':Ob,'PU':Ub,'PP':Hb}[nm]]")
patch(", [Hb])",", [Hb if T=='PPP' else Ub])")
patch("'PPU': [Hb, Hb, Hb], 'PUU': [Hb, Hb, Ob]", "'PPU': [Hb, Ub, Ub], 'PUU': [Ub, Ub, Ob]")
# UU antipodes are already in the full Gram boxes for PUU and UUU.
patch(", ('slice', ('PUU', 2)), ('slice', ('UUU', 0)), ('slice', ('UUU', 1)), ('slice', ('UUU', 2))","")
src+="\n    if not allok: raise ValueError('domain replay failed')\n"
with tempfile.TemporaryDirectory(dir=root) as td:
    f=Path(td)/"expanded.py"
    g=Path(td)/"data.json"
    f.write_text(src,encoding="utf8")
    g.write_bytes(cert)
    subprocess.run([sys.executable,'-I',str(f),str(g)],check=True,cwd=root)
print("Second checker passed expanded PP/PU/UU domains.")
