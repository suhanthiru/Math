"""Build scripts for an independent source-only checkout with cached
external libraries. Only the cloned project's directory receives artifacts.
Run inside the lean/ subdirectory of the package with lean on PATH and
only external libraries on LEAN_PATH. No project code is fetched."""
from hashlib import sha256
import os,sys,subprocess,re,time,json
from pathlib import Path

root = Path.cwd()
if not __debug__: raise RuntimeError("Please run without Python -O")
assert root.name=="lean" and (root.parent/"SHA256SUMS").is_file()
for entry in os.environ.get("LEAN_PATH","").split(os.pathsep):
    if not entry or not Path(entry).is_absolute() or (Path(entry)/"THG").exists() or (Path(entry)/"THG.olean").exists():
        raise ValueError("Supply only absolute external dependencies on LEAN_PATH")
out = root/"fresh"
out.mkdir(exist_ok="--resume" in sys.argv)
(out/"THG").mkdir(exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"]=str(out)+os.pathsep+env["LEAN_PATH"]
env["LEAN_NUM_THREADS"]="2"
env.pop("LEAN_SRC_PATH",None)
sys.stdout.reconfigure(encoding='utf-8')
def digest(p):
    return sha256(p.read_bytes()).hexdigest()
source_hash = {s[66:]:s[:64] for s in Path("../SHA256SUMS").read_text().splitlines()}
files = {p.stem:p for p in Path("THG").glob("*.lean")}
files["THG"]=Path("THG.lean")
for p in list(files.values()) + [Path("KernelReplay.lean")]:
    assert digest(p)==source_hash["lean/"+p.as_posix()],p
nchecks=files["THG"].read_text(encoding="utf-8-sig").count("#print axioms THG.")
assert nchecks==25
deps = {n:set(re.findall(r"^import THG\.([A-Za-z_]+)",p.read_text(encoding="utf-8-sig"),re.M)) for n,p in files.items()}
assert all(ds <= set(files) for ds in deps.values())
def run(cmd):
    r = subprocess.run(cmd,capture_output=True,encoding='utf-8',env=env)
    if r.returncode or r.stderr:
        print("command",cmd,"returned",r.returncode,r.stderr,r.stdout,flush=True)
    if r.returncode:
        raise RuntimeError("Failed to build "+str(cmd))
    return r.stdout
tool = run(["lean","--version"]).strip()
assert "4.24.0" in tool
print(tool,flush=True)
infofile=out/"records.json"
records=json.loads(infofile.read_text()) if infofile.is_file() else {}
compiled={}
def build(name):
    p=files[name]
    obj=out/p.with_suffix(".olean")
    key=sha256((tool+digest(p)+''.join(compiled[n] for n in sorted(deps[name]))).encode()).hexdigest()
    prior=records.get(name,{})
    if obj.exists() and prior.get("key")==key and prior.get("hash")==digest(obj):
        print("previously checked",p,flush=True)
        compiled[name]=key
        return
    t=time.perf_counter()
    print("starting",p,flush=True)
    msg=run(["lean","-o",str(obj),str(p)])
    if "declaration uses" in msg or "sorryAx" in msg: raise RuntimeError(msg)
    if name!="THG" and msg.strip(): print(msg,flush=True)
    if name=="THG":
        (out/"declarations.txt").write_text(msg,encoding="utf-8")
        assert msg.count("depends on axioms")==nchecks and "sorryAx" not in msg
    compiled[name]=key
    records[name]=dict(key=key,hash=digest(obj))
    infofile.write_text(json.dumps(records,indent=2))
    print("checked",p,round(time.perf_counter()-t,1),"s",flush=True)

done=set()
while len(done)<len(files):
    order=sorted(n for n,d in deps.items() if n not in done and d<=done)
    assert order
    for n in order:
        build(n)
    done.update(order)
print("Compiled",len(done),"modules from source files in the extracted archive.",flush=True)
replay=run(["lean","--run","KernelReplay.lean"])
assert replay.strip()==(Path("..")/"results"/"kernel-replay.txt").read_text(encoding="utf-8-sig").strip()
print(replay,flush=True)
print("Fresh replay agrees with the published kernel log.",flush=True)
